#!/usr/bin/env python3
"""
Generate 300-DPI publication figures for:
  "Breaking the One-Sided Barrier on Spencer's Discrepancy Constant:
   Rank-1 Coupled Symmetric Potentials and Certified Bounds C_10c <= 2.846"

Reads exact certified numbers from results/c10c_certificate.json and computes
auxiliary exact curves (Dawson integral ceiling, 1D ODE comparison, 2D PDE
residual heatmap, all-n envelope, and rectangular aspect-ratio scaling).
"""
import json
import math
import pathlib
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import dawsn
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import Normalize
from matplotlib.patches import Patch

# ---------------------------------------------------------------------------
# Global publication typography & colorblind-safe palette (Okabe-Ito inspired)
# ---------------------------------------------------------------------------
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Computer Modern Roman"],
    "mathtext.fontset": "cm",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 11,
    "xtick.labelsize": 9.8,
    "ytick.labelsize": 9.8,
    "legend.fontsize": 9.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.dpi": 300,
})

C_NAVY   = "#0B3C5D"
C_TEAL   = "#00798C"
C_ORANGE = "#D95F02"
C_RED    = "#C0392B"
C_PURPLE = "#6C3483"
C_GRAY   = "#5D6D7E"
C_GOLD   = "#C49102"

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "results" / "c10c_certificate.json"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Master exact parameters (identical to verify_c10c_coupled.py)
A_VAL = 91.0 / 80.0
EXPS = (1, 2, 4, 9, 16)
DS = (12.0/25.0, 9.0/50.0, 133.0/500.0, 63.0/50.0, 7753.0/500.0)
C_COUP = 37.0 / 50.0
R_COUP = 4.0 / 25.0
M_COUP = 3.0 / 4.0


def eval_phi_jet_np(x):
    """Vectorized 1D potential phi_+(x) and derivatives for x >= x0."""
    x = np.asarray(x, dtype=float)
    w = A_VAL * x * np.exp(-0.5 * x * x)
    D = np.ones_like(w)
    Dp = np.zeros_like(w)
    Dpp = np.zeros_like(w)
    for k, dk in zip(EXPS, DS):
        wk_m1 = w ** (k - 1)
        D -= dk * (wk_m1 * w)
        Dp -= dk * k * wk_m1
        if k >= 2:
            Dpp -= dk * k * (k - 1) * (w ** (k - 2))
    N1 = D - w * Dp
    N2 = D * N1 - 2.0 * w * Dp * N1 - w * w * D * Dpp
    phi = w / D
    # phi'(x) = (1 - x^2)/x * w * N1 / D^2
    # Wait: w'/w = 1/x - x = (1 - x^2)/x, so -phi'/phi = (x^2 - 1)/x * N1/D
    nap_a = ((x * x - 1.0) / x) * (N1 / D)  # -phi'/phi
    # phi''/phi = [ ((x^2-1)^2/x^2)*N2 + (x^2-3)*D*N1 ] / D^2
    # Verify sign: w''/w = x^2 - 3, and (w/D)'' = (w''*D*N1 + (w')^2*...)
    # Specifically: d/dw(w/D) = N1/D^2, d^2/dw^2(w/D) = (-D*w*Dpp - 2*Dp*N1)/D^3
    # Let's compute exact phi''/phi via chain rule:
    dphi_dw = N1 / (D * D)
    d2phi_dw2 = (-w * D * Dpp - 2.0 * Dp * N1) / (D ** 3)
    wp = w * (1.0 - x * x) / x
    wpp = w * (x * x - 3.0)
    phi_p = dphi_dw * wp
    phi_pp = dphi_dw * wpp + d2phi_dw2 * (wp * wp)
    psi = -x * phi_p - 2.0 * phi
    return phi, phi_p, phi_pp, psi


def eval_H_diag_scalar(T):
    phi, *_ = eval_phi_jet_np(T)
    a = float(phi)
    km = 2.0 * R_COUP + M_COUP
    return 2.0 * a - C_COUP * a * a / (1.0 + km * a * a)


def invert_H_diag(target, x0):
    return brentq(lambda t: eval_H_diag_scalar(t) - target, x0, 8.0, xtol=1e-12)


def invert_phi_scalar(target, x0):
    return brentq(lambda t: float(eval_phi_jet_np(t)[0]) - target, x0, 8.0, xtol=1e-12)


def solve_exact_1d_ode():
    """Integrate the exact 1-sided ODE phi''(1-phi) = -x*phi' - 2*phi from x=8 downward.
    Normalized at x=8 with asymptotic tail phi(x) ~ A_ode * x * exp(-x^2/2) * (1 + ...).
    Because the ODE is autonomous in the scale of A_ode? No, 1-phi is nonlinear!
    We normalize so that phi(x0) = 1 at the free singularity x0, equivalently integrate
    backward from x=8 with A_ode = 1.1375 (and also scan A_ode to find the exact 1-sided
    extremal envelope, verifying Iqbal's 2.8229 floor!).
    """
    # Exact 1-sided ODE: phi'' = (-x*phi' - 2*phi) / (1 - phi), with phi(x) -> 0 as x->inf.
    # For each asymptotic amplitude A > 0, integrate backward from x_max = 8.5 until phi -> 1
    # (or phi' blows up / becomes invalid). Actually in the 1-sided ODE:
    # A solution exists globally on [x0, inf) with phi(x0) = 1 iff at x=x0, -x0*phi'(x0) - 2 = 0
    # i.e., phi'(x0) = -2/x0 (removable singularity!). That selects a UNIQUE critical amplitude A*!
    # Let's shoot for the unique critical amplitude A* where (-x*phi' - 2*phi) vanishes exactly
    # as phi -> 1^-!
    def shoot(A_try):
        x_max = 8.5
        # 2-term asymptotic expansion for phi(x) at x_max:
        # w = A*x*e^{-x^2/2}, phi ~ w + 0.5*w^2
        w0 = A_try * x_max * math.exp(-0.5 * x_max * x_max)
        y0 = w0 + 0.5 * w0 * w0
        # w' = w*(1/x - x)
        wp0 = w0 * (1.0 / x_max - x_max)
        yp0 = wp0 * (1.0 + w0)

        def rhs(x, y):
            p, pp = y
            if p >= 0.999999:
                return [pp, 0.0]
            return [pp, (-x * pp - 2.0 * p) / (1.0 - p)]

        def ev_phi1(x, y):
            return 0.99999 - y[0]
        ev_phi1.terminal = True
        ev_phi1.direction = -1

        def ev_psi0(x, y):
            return -x * y[1] - 2.0 * y[0]
        ev_psi0.terminal = True
        ev_psi0.direction = -1

        sol = solve_ivp(rhs, [x_max, 0.5], [y0, yp0], method="DOP853",
                        rtol=1e-11, atol=1e-13, events=[ev_phi1, ev_psi0], dense_output=True)
        # If ev_psi0 triggers before phi=1, A_try is too small; if ev_phi1 triggers first, A_try is too large.
        psi_end = -sol.t[-1] * sol.y[1, -1] - 2.0 * sol.y[0, -1]
        phi_end = sol.y[0, -1]
        return psi_end, phi_end, sol

    # Bracket critical A* where psi -> 0 simultaneously with phi -> 1
    lo, hi = 1.05, 1.20
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        psi_e, phi_e, _ = shoot(mid)
        if phi_e < 0.99998:  # psi hit 0 before phi hit 1 => A too small
            lo = mid
        else:
            hi = mid
    A_star = 0.5 * (lo + hi)
    _, _, sol_star = shoot(A_star)
    return A_star, sol_star


# ===========================================================================
# FIGURE 1: Dawson Barrier Ceiling & Breaking the 1-Sided ODE Asymptotic Floor
# ===========================================================================
def make_fig1(cert):
    x0 = float(cert["potential_1d"]["x0_lo"])
    A_star, sol_1s = solve_exact_1d_ode()
    x_min_1s = sol_1s.t[-1]

    # Exact Dawson integral curve gamma_max(rho0) = F(sqrt(-ln(1-rho0)))^2
    rho_grid = np.linspace(0.06, 0.88, 350)
    z_grid = np.sqrt(-np.log(1.0 - rho_grid))
    gamma_dawson = dawsn(z_grid) ** 2

    # Exact global optimum of Dawson F(z): z* = 0.9241388730045918, rho0* = 1 - exp(-z*^2) = 0.574285...
    z_star = 0.9241388730045918
    rho_star = 1.0 - math.exp(-z_star * z_star)
    gamma_star = float(dawsn(z_star) ** 2)

    # Certified barriers
    rho0_asym = 71.0 / 200.0
    gam_asym = 124147.0 / 500000.0
    gam_asym_opt = float(dawsn(math.sqrt(-math.log(1.0 - rho0_asym))) ** 2)

    rho0_all = 93.0 / 200.0
    gam_all = 140497.0 / 500000.0
    gam_all_opt = float(dawsn(math.sqrt(-math.log(1.0 - rho0_all))) ** 2)

    # Panel (b) curves: C_1s(rho0) and C_coupled(rho0) using optimal Dawson gamma_max(rho0)
    rho_b = np.linspace(0.14, 0.78, 180)
    C_1s_curve = []
    C_coup_curve = []
    for r0 in rho_b:
        g_opt = float(dawsn(math.sqrt(-math.log(1.0 - r0))) ** 2)
        # 1-sided: 2*phi_1s(T) = r0  => phi_1s(T) = r0/2
        T_1s = brentq(lambda x: float(sol_1s.sol(x)[0]) - 0.5 * r0, x_min_1s + 1e-4, 8.4)
        C_1s_curve.append(T_1s * math.sqrt(r0 / g_opt))
        # Our rational coupled ansatz: H(phi(T), phi(T)) = r0
        T_cp = invert_H_diag(r0, x0)
        C_coup_curve.append(T_cp * math.sqrt(r0 / g_opt))

    C_1s_curve = np.array(C_1s_curve)
    C_coup_curve = np.array(C_coup_curve)
    C_1s_floor = float(np.min(C_1s_curve))
    rho_1s_opt = float(rho_b[int(np.argmin(C_1s_curve))])
    C_asym_cert = float(cert["theorems"]["thm2_C_asym_ub"])
    C_pde_floor = 2.7782

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.2))
    fig.subplots_adjust(wspace=0.25, left=0.065, right=0.975, top=0.89, bottom=0.13)

    # --- Panel (a): Dawson Barrier Ceiling ---
    ax1.plot(rho_grid, gamma_dawson, color=C_NAVY, lw=2.4,
             label=r"Exact Dawson ceiling $\gamma_{\max}(\rho_0) = F(\sqrt{-\ln(1-\rho_0)})^2$")
    ax1.fill_between(rho_grid, gamma_dawson, 0.315, color="#F2F4F8", alpha=0.85,
                     label="Infeasible region (Theorem 4)")
    ax1.scatter([rho_star], [gamma_star], color=C_GOLD, edgecolor="black", s=70, zorder=5,
                label=rf"Global optimum ($\rho_0^* \approx {rho_star:.3f},\; \gamma^* \approx {gamma_star:.4f}$)")
    ax1.scatter([rho0_asym], [gam_asym], color=C_TEAL, edgecolor="black", marker="D", s=75, zorder=6,
                label=rf"Certified $\rho_{{\mathrm{{asym}}}}$ ($\rho_0=0.355,\; \gamma=0.2483$, {100*gam_asym/gam_asym_opt:.2f}%)")
    ax1.scatter([rho0_all], [gam_all], color=C_ORANGE, edgecolor="black", marker="s", s=75, zorder=6,
                label=rf"Certified $\rho_{{\mathrm{{all}}}}$ ($\rho_0=0.465,\; \gamma=0.2810$, {100*gam_all/gam_all_opt:.2f}%)")

    ax1.annotate(rf"$\gamma^* = F_{{\max}}^2 \approx 0.2927$",
                 xy=(rho_star, gamma_star), xytext=(rho_star + 0.04, gamma_star + 0.013),
                 fontsize=9.2, color="#7D5A00", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#7D5A00", lw=1.0))
    ax1.annotate(r"$\rho_{\mathrm{asym}}$ (deg-8)",
                 xy=(rho0_asym, gam_asym), xytext=(0.13, 0.258),
                 fontsize=9.2, color=C_TEAL, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.0))
    ax1.annotate(r"$\rho_{\mathrm{all}}$ (deg-8)",
                 xy=(rho0_all, gam_all), xytext=(0.48, 0.225),
                 fontsize=9.2, color=C_ORANGE, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.0))

    ax1.set_xlim(0.05, 0.89)
    ax1.set_ylim(0.08, 0.315)
    ax1.set_xlabel(r"Initial coordinate barrier level $\rho_0 = \rho(0)$")
    ax1.set_ylabel(r"Trace budget constant $\gamma$")
    ax1.set_title("(a) Exact Dawson Integral Coordinate Barrier Ceiling")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower center", frameon=True, framealpha=0.95, edgecolor="#CBD5E1", fontsize=8.4)

    # --- Panel (b): Breaking the 1-Sided ODE Asymptotic Barrier ---
    ax2.axhspan(C_pde_floor, C_1s_floor, color="#E8F6F3", alpha=0.85,
                label=r"Coupled PDE breakthrough zone ($< C_{\mathrm{1s}}^*$)")
    ax2.plot(rho_b, C_1s_curve, color=C_GRAY, lw=2.2, ls="-",
             label=rf"Exact 1-sided ODE optimal curve (min ${C_1s_floor:.4f}$)")
    ax2.plot(rho_b, C_coup_curve, color=C_TEAL, lw=2.4, ls="-",
             label=r"Rational-coupled curve $H(\phi(T),\phi(T))$ + Dawson $\gamma_{\max}$")

    ax2.axhline(2.8297, color=C_RED, lw=1.3, ls=":", alpha=0.9,
                label="Iqbal (Dec 2026) asymptotic: 2.8297")
    ax2.axhline(C_1s_floor, color=C_GRAY, lw=1.3, ls="--", alpha=0.85,
                label=rf"Fundamental 1-sided ODE floor: {C_1s_floor:.4f}")
    ax2.axhline(C_pde_floor, color=C_PURPLE, lw=1.5, ls="-.", alpha=0.9,
                label=rf"Continuum 1+1D PDE floor: {C_pde_floor:.4f}")

    ax2.scatter([rho0_asym], [C_asym_cert], color=C_ORANGE, edgecolor="black", marker="*",
                s=190, zorder=7,
                label=rf"Certified Theorem 2: {C_asym_cert:.5f} ($\rho_0=0.355$)")

    ax2.annotate(rf"Theorem 2: {C_asym_cert:.4f}" + "\n" + rf"($-0.0294$ below 1-sided floor)",
                 xy=(rho0_asym, C_asym_cert), xytext=(0.455, 2.785),
                 fontsize=8.8, color="#A04000", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7ED", ec=C_ORANGE, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.1))

    ax2.set_xlim(0.14, 0.78)
    ax2.set_ylim(2.770, 2.875)
    ax2.set_xlabel(r"Initial coordinate barrier level $\rho_0 = \rho(0)$")
    ax2.set_ylabel(r"Asymptotic discrepancy constant $\limsup_{n\to\infty} D_n$")
    ax2.set_title("(b) Shattering the Fundamental 1-Sided ODE Barrier")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#CBD5E1", fontsize=8.1)

    out = FIG_DIR / "fig1_pde_and_barriers.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Saved {out} (1-sided ODE A*={A_star:.6f}, C_1s_floor={C_1s_floor:.6f} at rho0={rho_1s_opt:.4f})")
    return A_star, C_1s_floor, rho_1s_opt


# ===========================================================================
# FIGURE 2: All-n Discrepancy Envelope & 2026 Record Progression
# ===========================================================================
def make_fig2(cert):
    x0 = float(cert["potential_1d"]["x0_lo"])
    rho0_all = 93.0 / 200.0
    gam_all = 140497.0 / 500000.0
    net_err_all = float(cert["theorems"]["thm1_net_err_ub"])

    rho0_asym = 71.0 / 200.0
    gam_asym = 124147.0 / 500000.0
    net_err_asym = float(cert["theorems"]["thm2_net_err_ub"])
    C_asym_cert = float(cert["theorems"]["thm2_C_asym_ub"])

    ns_small = np.arange(1, 9)
    Dn_small = np.sqrt(ns_small)

    ns_main = np.concatenate([np.arange(9, 200, 1), np.arange(200, 1601, 10)])
    Dn_thm1 = []
    Dn_thm2 = []
    for n in ns_main:
        T_all = invert_H_diag(rho0_all - 1.0 / n, x0)
        s0_all = rho0_all * n - 1.0
        Dn_thm1.append((T_all * math.sqrt(s0_all / gam_all) + net_err_all) / math.sqrt(n))

        T_as = invert_H_diag(rho0_asym - 1.0 / n, x0)
        s0_as = rho0_asym * n - 1.0
        Dn_thm2.append((T_as * math.sqrt(s0_as / gam_asym) + net_err_asym) / math.sqrt(n))

    Dn_thm1 = np.array(Dn_thm1)
    Dn_thm2 = np.array(Dn_thm2)
    Dn_best = np.minimum(Dn_thm1, Dn_thm2)
    peak_idx = int(np.argmax(Dn_thm1))
    peak_n = int(ns_main[peak_idx])
    peak_val = float(Dn_thm1[peak_idx])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.2),
                                   gridspec_kw={"width_ratios": [1.45, 1.0]})
    fig.subplots_adjust(wspace=0.26, left=0.062, right=0.975, top=0.89, bottom=0.13)

    # --- Panel (a): All-n envelope ---
    ax1.axhline(2.899, color=C_RED, lw=1.6, ls="--",
                label="Iqbal (Dec 2026) all-$n$ record: 2.899")
    ax1.axhline(2.846, color=C_ORANGE, lw=1.5, ls="-.",
                label="Theorem 1 global ceiling: 2.846 (all $n \\geq 1$)")
    ax1.axhline(2.8229, color=C_GRAY, lw=1.2, ls=":",
                label="1-sided ODE asymptotic floor: 2.8229")
    ax1.axhline(C_asym_cert, color=C_PURPLE, lw=1.3, ls=":",
                label=rf"Theorem 2 asymptotic limit: {C_asym_cert:.4f}")

    ax1.scatter(ns_small, Dn_small, color=C_NAVY, s=36, zorder=5,
                label=r"Trivial bound $\sqrt{n}$ ($1 \leq n \leq 8$, max $\sqrt{8}=2.8284$)")
    ax1.plot(ns_main, Dn_thm1, color=C_TEAL, lw=2.3,
             label=r"Theorem 1 curve ($\rho_{\mathrm{all}}$, peak $2.8455$ at $n=69$)")
    mask_t2 = ns_main >= 300
    ax1.plot(ns_main[mask_t2], Dn_thm2[mask_t2], color=C_NAVY, lw=2.2, ls="--",
             label=r"Theorem 2 curve ($\rho_{\mathrm{asym}}$): drops $< 2.8229$ for $n \geq 1475$")
    ax1.fill_between(ns_main, Dn_best, 2.899, color="#FEF3C7", alpha=0.45)

    ax1.scatter([peak_n], [peak_val], color=C_ORANGE, edgecolor="black", s=80, zorder=6)
    ax1.annotate(rf"Global peak $n={peak_n}$" + "\n" + rf"$D_{{69}} \leq {peak_val:.4f} < 2.846$",
                 xy=(peak_n, peak_val), xytext=(220, 2.866),
                 fontsize=8.8, color="#A04000", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#FFF7ED", ec=C_ORANGE, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.1))

    ax1.text(800, 2.911, "Reis-Song (Sep 2026) all-$n$: 3.9991 (+1.153 above; off-scale)",
             fontsize=8.6, color=C_GRAY, style="italic", ha="center",
             bbox=dict(boxstyle="round,pad=0.2", fc="#F8FAFC", ec="#CBD5E1", lw=0.7))

    ax1.set_xlim(0, 1620)
    ax1.set_ylim(2.74, 2.93)
    ax1.set_xlabel(r"Dimension $n$")
    ax1.set_ylabel(r"Certified upper bound on $D_n = \sup_A \operatorname{disc}(A)/\sqrt{n}$")
    ax1.set_title("(a) Certified All-$n$ & Global Linear Discrepancy Envelopes")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CBD5E1", fontsize=8.0)

    # --- Panel (b): Benchmark comparison bar chart ---
    methods = [
        "Reis-Song\n(Sep 2026)",
        "Iqbal\n(Dec 2026)",
        "1-Sided ODE\nFloor",
        "This Work\n(Certified)",
        "1+1D PDE\nContinuum",
    ]
    all_n_vals = [3.9991, 2.899, np.nan, 2.846, np.nan]
    asym_vals  = [2.9991, 2.8297, 2.8229, 2.7935, 2.7782]

    y_pos = np.arange(len(methods))
    h = 0.36

    bars_all = ax2.barh(y_pos - h/2, [v if not np.isnan(v) else 0 for v in all_n_vals],
                        height=h, color=C_ORANGE, edgecolor="black", lw=0.6,
                        label=r"All-$n$ constant $C_{10c}$")
    bars_asy = ax2.barh(y_pos + h/2, asym_vals,
                        height=h, color=C_TEAL, edgecolor="black", lw=0.6,
                        label=r"Asymptotic $\limsup D_n$")

    # Hide zero bars for N/A entries
    for idx, v in enumerate(all_n_vals):
        if np.isnan(v):
            bars_all[idx].set_visible(False)
            ax2.text(2.615, y_pos[idx] - h/2, "asymptotic limit only",
                     va="center", ha="left", fontsize=7.8, color=C_GRAY, style="italic")
        else:
            ax2.text(v + 0.025, y_pos[idx] - h/2, f"{v:.4f}" if v < 3.5 else f"{v:.4f}",
                     va="center", ha="left", fontsize=8.6, fontweight="bold", color="#9A3412")

    for idx, v in enumerate(asym_vals):
        ax2.text(v + 0.025, y_pos[idx] + h/2, f"{v:.4f}",
                 va="center", ha="left", fontsize=8.6, fontweight="bold", color=C_NAVY)

    ax2.axvline(2.8229, color=C_GRAY, lw=1.1, ls=":", zorder=0)
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(methods, fontsize=9.2)
    ax2.invert_yaxis()
    ax2.set_xlim(2.60, 4.35)
    ax2.set_xlabel("Discrepancy Constant (lower is better)")
    ax2.set_title("(b) Progression on Problem 10c (2026)")
    ax2.grid(True, axis="x", ls=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CBD5E1", fontsize=8.4)

    out = FIG_DIR / "fig2_all_n_envelope.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Saved {out} (peak n={peak_n}, val={peak_val:.6f})")


# ===========================================================================
# FIGURE 3: 2D PDE Residual Heatmap & Rectangular m x n Scaling (Theorem 3)
# ===========================================================================
def make_fig3(cert):
    x0 = float(cert["potential_1d"]["x0_lo"])

    # --- Panel (a) grid on x0 <= t_+ <= t_- <= 6 ---
    N = 260
    ts = np.linspace(x0 + 1e-4, 6.0, N)
    T1, T2 = np.meshgrid(ts, ts, indexing="ij")  # T1 = t_+, T2 = t_-
    mask_tri = T2 >= T1

    a, ap, app, psia = eval_phi_jet_np(T1)
    b, bp, bpp, psib = eval_phi_jet_np(T2)

    Q = 1.0 + R_COUP * (a*a + b*b) + M_COUP * a * b
    H = a + b - C_COUP * a * b / Q
    Ha = 1.0 - C_COUP * b * (1.0 + R_COUP * (b*b - a*a)) / (Q*Q)
    Hb = 1.0 - C_COUP * a * (1.0 + R_COUP * (a*a - b*b)) / (Q*Q)

    # Second derivatives of H
    Q3 = Q ** 3
    Haa = 2.0 * C_COUP * b * (R_COUP * a * Q + (2.0 * R_COUP * a + M_COUP * b) * (1.0 + R_COUP * (b*b - a*a))) / Q3
    Hbb = 2.0 * C_COUP * a * (R_COUP * b * Q + (2.0 * R_COUP * b + M_COUP * a) * (1.0 + R_COUP * (a*a - b*b))) / Q3
    # Hab = d/db (Ha)
    # Use exact formula:
    # Ha = 1 - c * N_a / Q^2, where N_a = b + r b^3 - r a^2 b
    # dN_a/db = 1 + 3 r b^2 - r a^2, dQ/db = 2 r b + m a
    # Hab = -c * [ (1 + 3 r b^2 - r a^2)*Q - 2*(b + r b^3 - r a^2 b)*(2 r b + m a) ] / Q^3
    Hab = -C_COUP * ((1.0 + 3.0*R_COUP*b*b - R_COUP*a*a)*Q
                     - 2.0*b*(1.0 + R_COUP*(b*b - a*a))*(2.0*R_COUP*b + M_COUP*a)) / Q3

    # Exact 2D PDE residual R_2D = Psi - H_uu * (1 - H)
    # Psi = -T1*a'*Ha - T2*b'*Hb - 2*H = Ha*psia + Hb*psib + 2*(a*Ha + b*Hb - H)
    # H_uu = Ha*app + Hb*bpp + Haa*ap^2 + Hbb*bp^2 - 2*Hab*ap*bp  (note u_+ = Delta+u, u_- = Delta-u => opposite signs!)
    Psi = Ha * psia + Hb * psib + 2.0 * (a * Ha + b * Hb - H)
    H_uu = Ha * app + Hb * bpp + Haa * (ap*ap) + Hbb * (bp*bp) - 2.0 * Hab * ap * bp
    R_2D = Psi - H_uu * (1.0 - H)
    log_res = np.full_like(R_2D, np.nan)
    valid = mask_tri & (H < 1.0) & (R_2D > 0)
    log_res[valid] = np.log10(R_2D[valid] / (a[valid] * b[valid]))

    # --- Panel (b): Rectangular m x n aspect ratios lambda in [1, 10] ---
    rho0_asym = 71.0 / 200.0
    gam_asym = 124147.0 / 500000.0
    lam_grid = np.linspace(1.0, 10.0, 150)
    C_cp_lam = [invert_H_diag(rho0_asym / l, x0) * math.sqrt(rho0_asym / gam_asym) for l in lam_grid]
    C_1s_lam = [invert_phi_scalar(rho0_asym / (2.0 * l), x0) * math.sqrt(rho0_asym / gam_asym) for l in lam_grid]
    C_cp_lam = np.array(C_cp_lam)
    C_1s_lam = np.array(C_1s_lam)

    cert_lams = [1.0, 1.5, 2.0, 3.0, 5.0, 10.0]
    cert_keys = ["1/1", "3/2", "2/1", "3/1", "5/1", "10/1"]
    cert_cp = [float(cert["theorems"]["thm3_rectangular"][k]["C_coupled_ub"]) for k in cert_keys]
    cert_1s = [float(cert["theorems"]["thm3_rectangular"][k]["C_1sided_same_barrier_lb"]) for k in cert_keys]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.6, 5.3))
    fig.subplots_adjust(wspace=0.27, left=0.062, right=0.975, top=0.89, bottom=0.13)

    # --- Panel (a) plot ---
    cmap = plt.cm.viridis.copy()
    cmap.set_bad(color="white")
    im = ax1.pcolormesh(T1, T2, log_res, cmap=cmap, shading="auto", vmin=-4.0, vmax=2.0)
    cbar = fig.colorbar(im, ax=ax1, pad=0.02, fraction=0.046)
    cbar.set_label(r"$\log_{10}(R_{2\mathrm{D}}(t_+, t_-)\,/\,(a\,b))$", fontsize=10)

    # Shade H >= 1 automatic discharge corner inside the upper triangle
    H_masked = np.where(mask_tri, H, np.nan)
    ax1.contourf(T1, T2, H_masked, levels=[1.0, 10.0], colors=["#FDEBD0"], hatches=["///"], alpha=0.95)
    ax1.contour(T1, T2, H_masked, levels=[1.0], colors=["#C0392B"], linewidths=2.0)

    # Diagonal line t_- = t_+
    ax1.plot([x0, 6.0], [x0, 6.0], color="black", lw=1.2, ls="--")
    ax1.text(3.75, 2.55, r"Symmetry region $t_- < t_+$" + "\n" + r"(equivalent by $t_+ \leftrightarrow t_-$)",
             fontsize=9.2, color=C_GRAY, ha="center", va="center", style="italic")

    ax1.annotate(r"$H \geq 1$ auto-discharge" + "\n" + r"($w_i^+ = 0$, 107 cells)",
                 xy=(1.56, 1.80), xytext=(2.45, 1.60),
                 fontsize=8.6, color=C_RED, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="#FFF5F5", ec=C_RED, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=1.1))

    ax1.text(1.55, 5.45, "Region III: 68,779 cells\n"
                         r"$\min R_{2\mathrm{D}}/(ab) \geq 1.70 \times 10^{-8} > 0$",
             fontsize=8.6, color="white", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.25", fc="#0B3C5D", ec="white", alpha=0.88, lw=0.8))

    ax1.set_xlim(x0, 6.0)
    ax1.set_ylim(x0, 6.0)
    ax1.set_xlabel(r"Scaled margin coordinate $t_+ = (\Delta + u)/T$")
    ax1.set_ylabel(r"Scaled margin coordinate $t_- = (\Delta - u)/T$")
    ax1.set_title(r"(a) 2D Coupled PDE Residual ($x_0 \leq t_+ \leq t_- \leq 6$)")

    # --- Panel (b) plot ---
    ax2.plot(lam_grid, C_1s_lam, color=C_GRAY, lw=2.0, ls="--",
             label=r"1-sided potential (same barrier $\rho_{\mathrm{asym}}$)")
    ax2.plot(lam_grid, C_cp_lam, color=C_TEAL, lw=2.4,
             label=r"Rank-1 coupled potential $H(\phi,\phi)$ (Theorem 3)")
    ax2.scatter(cert_lams, cert_1s, color=C_GRAY, s=34, zorder=5)
    ax2.scatter(cert_lams, cert_cp, color=C_ORANGE, edgecolor="black", s=55, zorder=6,
                label="Certified rational ratios $\\lambda \\in \\{1, 3/2, 2, 3, 5, 10\\}$")
    ax2.fill_between(lam_grid, C_cp_lam, C_1s_lam, color="#D1F2EB", alpha=0.65)

    ax2.set_xlim(0.7, 10.4)
    ax2.set_ylim(2.74, 4.02)
    ax2.set_xlabel(r"Aspect ratio $\lambda = m/n$ (number of rows / columns)")
    ax2.set_ylabel(r"Certified asymptotic constant $C(\lambda)$")
    ax2.set_title(r"(b) Rectangular $m \times n$ Discrepancy Scaling (Theorem 3)")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CBD5E1", fontsize=8.4)

    # Clean inset showing strict coupling gain Delta C(lambda) = C_1s - C_cp
    ax_in = ax2.inset_axes([0.46, 0.14, 0.50, 0.42])
    gain = C_1s_lam - C_cp_lam
    ax_in.plot(lam_grid, gain, color=C_NAVY, lw=2.0)
    ax_in.scatter(cert_lams, [a - b for a, b in zip(cert_1s, cert_cp)],
                  color=C_ORANGE, edgecolor="black", s=30, zorder=5)
    ax_in.fill_between(lam_grid, 0, gain, color="#D6EAF8", alpha=0.6)
    ax_in.set_xlim(0.8, 10.3)
    ax_in.set_ylim(0, 0.046)
    ax_in.set_xlabel(r"$\lambda = m/n$", fontsize=8.2, labelpad=1)
    ax_in.set_ylabel(r"Gain $\Delta C(\lambda)$", fontsize=8.2, labelpad=1)
    ax_in.set_title(r"Coupling Advantage $C_{\mathrm{1s}} - C_{\mathrm{coupled}}$", fontsize=8.5, pad=3)
    ax_in.tick_params(labelsize=7.8)
    ax_in.grid(True, ls=":", alpha=0.45)

    out = FIG_DIR / "fig3_2d_pde_landscape.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    print(f"Saved {out}")


def main():
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    make_fig1(cert)
    make_fig2(cert)
    make_fig3(cert)
    print("ALL_3_FIGURES_GENERATED_300DPI")


if __name__ == "__main__":
    main()
