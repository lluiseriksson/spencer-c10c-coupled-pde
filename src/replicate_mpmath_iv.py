#!/usr/bin/env python3
"""
Completely independent second-tool replicator using mpmath.iv (multi-precision
directed-rounding interval arithmetic, 40 decimal digits, zero dependency on
src/verify_c10c_coupled.py or Python's decimal module).

Independently re-certifies:
  1. 1D potential phi_+(x) on [x0, 6] + analytic tail x >= 6 + C^2 cubic gluing;
  2. 2D coupled PDE inequality across ALL three regions (I, IIa/IIb, III);
  3. Theorems 1, 2, and 3 (C_10c <= 2.846, limsup D_n <= 2.7936,
     disc(A) <= 2.794*sqrt(n) + 1.11, and rectangular aspect ratios).
"""
from fractions import Fraction
import json
import pathlib
import time
import mpmath
from mpmath import iv

iv.dps = 40  # 40-digit rigorous interval arithmetic in mpmath.iv

# Exact rational master parameters
A_Q = Fraction(91, 80)
EXPS = (1, 2, 4, 9, 16)
D_QS = (
    Fraction(12, 25),
    Fraction(9, 50),
    Fraction(133, 500),
    Fraction(63, 50),
    Fraction(7753, 500),
)
C_Q = Fraction(37, 50)
R_Q = Fraction(4, 25)
M_Q = Fraction(3, 4)
C3_Q = Fraction(50, 1)

RHO_ASYM_B = (Fraction(71, 200), Fraction(-61, 2000), Fraction(37, 5000), Fraction(-1, 625))
GAMMA_ASYM = Fraction(124147, 500000)
RHO_ALL_B = (Fraction(93, 200), Fraction(-38, 625), Fraction(11, 500), Fraction(-3, 500))
GAMMA_ALL = Fraction(140497, 500000)
DELTA_Q = Fraction(11, 40)


def qiv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


A_IV = qiv(A_Q)
D_IVS = tuple(qiv(q) for q in D_QS)
C_IV = qiv(C_Q)
R_IV = qiv(R_Q)
M_IV = qiv(M_Q)
SHIFT_IV = qiv(C_Q / (2 * R_Q))
MARG_IV = qiv(Fraction(1) - C_Q * C_Q / (4 * R_Q))


def clamp_nonneg(x):
    lo = x.a if x.a > 0 else mpmath.mpf(0)
    hi = x.b if x.b > 0 else mpmath.mpf(0)
    return iv.mpf([lo, hi])


def eval_w_iv(x):
    # w(x) = A * x * exp(-x^2/2) is strictly decreasing for x >= 1
    xa = iv.mpf(x.a)
    xb = iv.mpf(x.b)
    w_hi = (A_IV * xa * iv.exp(-xa * xa / 2)).b
    w_lo = (A_IV * xb * iv.exp(-xb * xb / 2)).a
    return iv.mpf([w_lo, w_hi])


def eval_D_jet(w):
    def pt(wp):
        D = iv.mpf(1)
        negD1 = iv.mpf(0)
        negD2 = iv.mpf(0)
        for p, dj in zip(EXPS, D_IVS):
            D -= dj * (wp ** p)
            negD1 += p * dj * (wp ** (p - 1))
            if p >= 2:
                negD2 += (p * (p - 1)) * dj * (wp ** (p - 2))
        return D, negD1, negD2

    D_lo_w, nD1_lo_w, nD2_lo_w = pt(iv.mpf(w.a))
    D_hi_w, nD1_hi_w, nD2_hi_w = pt(iv.mpf(w.b))
    D = iv.mpf([D_hi_w.a, D_lo_w.b])
    negD1 = iv.mpf([nD1_lo_w.a, nD1_hi_w.b])
    negD2 = iv.mpf([nD2_lo_w.a, nD2_hi_w.b])
    # N1 = D + w*(-D') = 1 + sum (p-1) d_p w^p (monotone increasing in w)
    N1_lo = (D_lo_w + iv.mpf(w.a) * nD1_lo_w).a
    N1_hi = (D_hi_w + iv.mpf(w.b) * nD1_hi_w).b
    N1 = iv.mpf([N1_lo, N1_hi])
    N2 = w * D * negD2 + 2 * negD1 * N1
    return D, negD1, negD2, N1, N2


_phi_cache = {}


def eval_phi_jet(x_lo, x_hi):
    key = (x_lo, x_hi)
    res = _phi_cache.get(key)
    if res is not None:
        return res
    x = iv.mpf([x_lo, x_hi])
    w = eval_w_iv(x)
    D, negD1, negD2, N1, N2 = eval_D_jet(w)
    # phi = w/D is strictly decreasing in x (increasing in w)
    w_a = A_IV * iv.mpf(x_lo) * iv.exp(-iv.mpf(x_lo) ** 2 / 2)
    w_b = A_IV * iv.mpf(x_hi) * iv.exp(-iv.mpf(x_hi) ** 2 / 2)
    D_a, *_ = eval_D_jet(w_a)
    D_b, *_ = eval_D_jet(w_b)
    phi = iv.mpf([(w_b / D_b).a, (w_a / D_a).b])

    x2 = x * x
    D2 = D * D
    D3 = D2 * D
    nap_a = (N1 / D) * ((x2 - 1) / x)
    psi_a = (N1 * (x2 - 1) - 2 * D) / D
    app_a = (N1 * (x2 - 3)) / D + (N2 * ((x2 - 1) ** 2) * w) / (x2 * D2)
    P1D = x2 * D * (N1 * (x2 - 3) + 2 * D * negD1) - (D - w) * N2 * ((x2 - 1) ** 2)
    ea_a = P1D * w / (x2 * D3)
    res = (w, D, N1, N2, phi, nap_a, app_a, psi_a, P1D, ea_a)
    if len(_phi_cache) < 250000:
        _phi_cache[key] = res
    return res


def eval_H_jet(a, b):
    S = a + b
    P = a * b
    a2 = a * a
    b2 = b * b
    S2 = a2 + b2
    Q = 1 + R_IV * S2 + M_IV * P
    Q2 = Q * Q
    Q3 = Q2 * Q
    Qa = 2 * R_IV * a + M_IV * b
    Qb = 2 * R_IV * b + M_IV * a
    Na = 1 + R_IV * (b2 - a2)
    Nb = 1 + R_IV * (a2 - b2)

    H = S - C_IV * P / Q
    hma_b = (R_IV * ((a - SHIFT_IV) ** 2) + MARG_IV + R_IV * b2 + M_IV * P) / Q
    hmb_a = (R_IV * ((b - SHIFT_IV) ** 2) + MARG_IV + R_IV * a2 + M_IV * P) / Q
    Ha = 1 - C_IV * b * Na / Q2
    Hb = 1 - C_IV * a * Nb / Q2
    Haa_b = C_IV * (2 * R_IV * a * Q + 2 * Qa * Na) / Q3
    Hbb_a = C_IV * (2 * R_IV * b * Q + 2 * Qb * Nb) / Q3
    Hab = -C_IV * ((1 + 3 * R_IV * b2 - R_IV * a2) * Q - 2 * Qb * b * Na) / Q3
    eul2_ab = -2 * C_IV * (1 - R_IV * S2 - M_IV * P) / Q2
    return H, hma_b, hmb_a, Ha, Hb, Haa_b, Hbb_a, Hab, eul2_ab


def eval_H_diag(t):
    _, _, _, _, a, *_ = eval_phi_jet(t, t)
    km = 2 * R_IV + M_IV
    def hd(av):
        a2 = av * av
        return 2 * av - C_IV * a2 / (1 + km * a2)
    return iv.mpf([hd(iv.mpf(a.a)).a, hd(iv.mpf(a.b)).b])


def invert_H_diag_ub(target_iv, x0_hi, iters=55):
    lo, hi = x0_hi, mpmath.mpf(8)
    for _ in range(iters):
        mid = (lo + hi) / 2
        if eval_H_diag(mid).b < target_iv.a:
            hi = mid
        else:
            lo = mid
    assert eval_H_diag(hi).b < target_iv.a
    return hi


def invert_phi_lb(target_q, x0_hi, iters=55):
    targ = qiv(target_q)
    lo, hi = x0_hi, mpmath.mpf(8)
    for _ in range(iters):
        mid = (lo + hi) / 2
        _, _, _, _, phi_m, *_ = eval_phi_jet(mid, mid)
        if phi_m.a >= targ.b:
            lo = mid
        else:
            hi = mid
    assert eval_phi_jet(lo, lo)[4].a >= targ.b
    return lo


def karamata_B(b_tuple, R_q):
    b = list(b_tuple)
    c_poly = [b[0], b[1] - b[0], b[2] - b[1], b[3] - b[2], -b[3]]
    rho0 = c_poly[0]
    k = int(R_q // rho0)
    rem = qiv(R_q - k * rho0)
    # Solve rho(u) = rem for lower bound on u = sqrt(y)
    lo, hi = mpmath.mpf(0), mpmath.mpf(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        ym = iv.mpf(mid)
        val = qiv(c_poly[-1])
        for cf in reversed(c_poly[:-1]):
            val = val * ym + qiv(cf)
        if val.a >= rem.b:
            lo = mid
        else:
            hi = mid
    u_lo = iv.sqrt(iv.mpf(lo)).a
    return (iv.mpf(k + 1) - iv.mpf(u_lo)).b


def main():
    t0 = time.monotonic()
    # 1. Enclose x0
    lo, hi = mpmath.mpf("1.35"), mpmath.mpf("1.50")
    for _ in range(70):
        mid = (lo + hi) / 2
        phi_m = eval_phi_jet(mid, mid)[4]
        if phi_m.a > 1:
            lo = mid
        elif phi_m.b < 1:
            hi = mid
        else:
            break
    x0_lo, x0_hi = lo, hi
    assert eval_phi_jet(x0_lo, x0_lo)[4].a > 1 and eval_phi_jet(x0_hi, x0_hi)[4].b < 1

    # 2. 1D cover on [x0, 6] + analytic tail x >= 6 + gluing
    stack = [(x0_lo, mpmath.mpf(6))]
    cells_1d = 0
    min_P1D = mpmath.mpf("1e9")
    min_psi_a = mpmath.mpf("1e9")
    min_psi_a_half = mpmath.mpf("1e9")
    while stack:
        a_x, b_x = stack.pop()
        _, D, N1, _, phi, nap_a, app_a, psi_a, P1D, _ = eval_phi_jet(a_x, b_x)
        if D.a > 0 and N1.a > 0 and nap_a.a > 0 and app_a.a > 0 and psi_a.a > mpmath.mpf("0.116") and P1D.a > 0:
            cells_1d += 1
            if P1D.a < min_P1D:
                min_P1D = P1D.a
            if psi_a.a < min_psi_a:
                min_psi_a = psi_a.a
            if phi.b <= mpmath.mpf("0.5") and psi_a.a < min_psi_a_half:
                min_psi_a_half = psi_a.a
        else:
            mid = (a_x + b_x) / 2
            stack.append((mid, b_x))
            stack.append((a_x, mid))
    assert min_P1D > 0 and min_psi_a > mpmath.mpf("0.119") and min_psi_a_half > mpmath.mpf("1.16")

    # Analytic 1D tail x >= 6
    w6_hi = eval_w_iv(iv.mpf(6)).b
    D_t, nD1_t, _, N1_t, N2_t = eval_D_jet(iv.mpf([0, w6_hi]))
    K4 = D_t * N1_t - (D_t - iv.mpf([0, w6_hi])) * N2_t
    K2 = D_t * (-3 * N1_t + 2 * D_t * nD1_t) + 2 * (D_t - iv.mpf([0, w6_hi])) * N2_t
    K0 = -(D_t - iv.mpf([0, w6_hi])) * N2_t
    assert K4.a > 0 and (K4 * 36 + K2).a > 0 and (36 * (K4 * 36 + K2) + K0).a > 40

    # Cubic gluing at x0
    _, _, _, _, phi0, nap0, app0, _, _, _ = eval_phi_jet(x0_lo, x0_hi)
    x0_iv = iv.mpf([x0_lo, x0_hi])
    c1 = x0_iv * nap0 * phi0
    c2 = (x0_iv * x0_iv * app0 * phi0) / 2 - c1
    c3 = qiv(C3_Q)
    psi_glue_lb = ((c1 - 2) - ((2 * c2 - c1) ** 2) / (12 * c3)).a
    assert psi_glue_lb > mpmath.mpf("0.115")

    # 3. Region I ([1, 5/2] x [0, 1])
    reg1_cells = 0
    for b_lo, b_hi, kb in [(mpmath.mpf(0), mpmath.mpf("0.5"), qiv(Fraction(23, 20))),
                           (mpmath.mpf("0.5"), mpmath.mpf(1), qiv(Fraction(23, 200)))]:
        q1 = [(mpmath.mpf(1), mpmath.mpf("2.5"), b_lo, b_hi)]
        while q1:
            a0, a1, bb0, bb1 = q1.pop()
            a_iv = iv.mpf([a0, a1])
            b_iv = iv.mpf([bb0, bb1])
            _, _, _, Ha, Hb, _, _, _, eul = eval_H_jet(a_iv, b_iv)
            psi_lb = Ha * qiv(Fraction(23, 200)) + b_iv * (Hb * kb + a_iv * eul)
            if Ha.a > 0 and Hb.a > 0 and psi_lb.a > 0:
                reg1_cells += 1
            else:
                if (a1 - a0) >= (bb1 - bb0):
                    am = (a0 + a1) / 2
                    q1.extend([(a0, am, bb0, bb1), (am, a1, bb0, bb1)])
                else:
                    bm = (bb0 + bb1) / 2
                    q1.extend([(a0, a1, bb0, bm), (a0, a1, bm, bb1)])

    # 4. Region III (x0 <= t_+ <= t_- <= 6)
    knots = [x0_lo, mpmath.mpf("1.7"), mpmath.mpf("2.1"), mpmath.mpf("2.6"),
             mpmath.mpf("3.3"), mpmath.mpf("4.2"), mpmath.mpf("5.1"), mpmath.mpf(6)]
    q3 = [(knots[i], knots[i + 1], knots[j], knots[j + 1])
          for i in range(len(knots) - 1) for j in range(i, len(knots) - 1)]
    reg3_cells = 0
    reg3_Hge1 = 0
    reg3_min_res = mpmath.mpf("1e9")
    while q3:
        t1a, t1b, t2a, t2b = q3.pop()
        if t2b < t1a:
            continue
        _, _, _, _, a, nap_a, app_a, psia_a, _, ea_a = eval_phi_jet(t1a, t1b)
        _, _, _, _, b, nbp_b, bpp_b, psib_b, _, eb_b = eval_phi_jet(t2a, t2b)
        H, hma_b, hmb_a, Ha, Hb, Haa_b, Hbb_a, Hab, eul = eval_H_jet(a, b)
        b_br = Hb * psib_b + a * eul
        psi_over_a_lo = (Ha * psia_a).a if b_br.a >= 0 else (Ha * psia_a + (b / a) * b_br).a
        psi_ok = (Ha.a > 0 and Hb.a > 0 and psi_over_a_lo > 0)
        if psi_ok and H.a >= 1:
            reg3_cells += 1
            reg3_Hge1 += 1
            continue
        ea_pos = clamp_nonneg(ea_a)
        eb_pos = clamp_nonneg(eb_b)
        cross_ab = Haa_b * (nap_a ** 2) * a + Hbb_a * (nbp_b ** 2) * b - 2 * Hab * nap_a * nbp_b
        omH_pos = clamp_nonneg(1 - H)
        R_ab = Ha * (ea_pos / b + app_a * hma_b) + Hb * (eb_pos / a + bpp_b * hmb_a) + eul - cross_ab * omH_pos
        if psi_ok and cross_ab.a >= 0 and R_ab.a > 0:
            reg3_cells += 1
            if R_ab.a < reg3_min_res:
                reg3_min_res = R_ab.a
        else:
            if (t1b - t1a) >= (t2b - t2a):
                m1 = (t1a + t1b) / 2
                q3.extend([(t1a, m1, t2a, t2b), (m1, t1b, t2a, t2b)])
            else:
                m2 = (t2a + t2b) / 2
                q3.extend([(t1a, t1b, t2a, m2), (t1a, t1b, m2, t2b)])

    # 5. Region II (t_- >= 6): Sub-cases IIa and IIb
    b_max = eval_phi_jet(mpmath.mpf(6), mpmath.mpf(6))[4].b
    rND6 = (N1_t / D_t).b
    a35 = eval_phi_jet(mpmath.mpf("3.5"), mpmath.mpf("3.5"))[4].b
    w35 = iv.mpf([0, eval_w_iv(iv.mpf("3.5")).b])
    D35, _, _, N1_35, _ = eval_D_jet(w35)
    rND35 = (N1_35 / D35).b
    a_iia = iv.mpf([0, a35])
    b_iia = iv.mpf([0, b_max])
    _, hma_iia, hmb_iia, Ha_iia, Hb_iia, Haa_iia, Hbb_iia, Hab_iia, _ = eval_H_jet(a_iia, b_iia)
    assert Haa_iia.a >= 0 and Hbb_iia.a >= 0 and (-Hab_iia).a > 0
    al1 = (Ha_iia * hma_iia).a - Haa_iia.b * a35 * (rND35 ** 2)
    al2 = (Hb_iia * hmb_iia).a - Hbb_iia.b * b_max * (rND6 ** 2)
    bet = 2 * (-Hab_iia).b * rND35 * rND6
    gam_c = 3 * ((Ha_iia * hma_iia).a + (Hb_iia * hmb_iia).a) + 2 * C_IV.b
    kp, km_ = al1 - bet / 2, al2 - bet / 2
    assert kp > mpmath.mpf("0.20") and km_ > mpmath.mpf("0.20")
    iia_lb = kp * mpmath.mpf("12.25") + km_ * 36 - gam_c
    assert iia_lb > 4

    # Sub-case IIb
    iib_stack = [(x0_lo, mpmath.mpf("3.5"))]
    iib_cells = 0
    while iib_stack:
        u0, u1 = iib_stack.pop()
        _, _, _, _, a, nap_a, app_a, _, _, _ = eval_phi_jet(u0, u1)
        _, hma_b, hmb_a, Ha, Hb, Haa_b, Hbb_a, Hab, eul = eval_H_jet(a, b_iia)
        assert Haa_b.a >= 0 and Hbb_a.a >= 0 and (-Hab).a > 0
        oma = clamp_nonneg(1 - a)
        q2 = (Hb * hmb_a).a - max(mpmath.mpf(0), Hbb_a.b) * b_max * (rND6 ** 2)
        q1_ = 2 * max(mpmath.mpf(0), (-Hab).b) * (nap_a * oma).b * rND6
        q0 = 3 * (Hb * hmb_a).a + max(mpmath.mpf(0), (-eul).b) + max(mpmath.mpf(0), Haa_b.b) * ((nap_a ** 2) * a * oma).b - (Ha * app_a * hma_b).a
        if q2 > 0 and (12 * q2 - q1_) > 0 and (36 * q2 - 6 * q1_ - q0) > 1:
            iib_cells += 1
        else:
            um = (u0 + u1) / 2
            iib_stack.extend([(um, u1), (u0, um)])

    # 6. Replicate Theorems 1, 2, 3
    x_del = invert_phi_lb(DELTA_Q, x0_hi)
    B_all = karamata_B(RHO_ALL_B, Fraction(1) + DELTA_Q)
    E_all = (iv.mpf(B_all) - iv.sqrt(qiv(DELTA_Q / GAMMA_ALL)) * iv.mpf(x_del)).b
    peak_Dn = mpmath.mpf(0)
    peak_n = 0
    for n in range(9, 121):
        T_n = invert_H_diag_ub(qiv(RHO_ALL_B[0] - Fraction(1, n)), x0_hi, iters=32)
        Dn = ((iv.mpf(T_n) * iv.sqrt(qiv((RHO_ALL_B[0] * n - 1) / GAMMA_ALL)) + iv.mpf(E_all)) / iv.sqrt(iv.mpf(n))).b
        assert Dn < mpmath.mpf("2.846")
        if Dn > peak_Dn:
            peak_Dn, peak_n = Dn, n

    blocks_1 = [(121, 130), (130, 140), (140, 152), (152, 166), (166, 185),
                (185, 210), (210, 245), (245, 300), (300, 400), (400, 600),
                (600, 1000), (1000, None)]
    tail_all = mpmath.mpf(0)
    for na, nb in blocks_1:
        T_hi = invert_H_diag_ub(qiv(RHO_ALL_B[0] - Fraction(1, na)), x0_hi, iters=38)
        s_hi = RHO_ALL_B[0] if nb is None else (RHO_ALL_B[0] - Fraction(1, nb))
        ub = (iv.mpf(T_hi) * iv.sqrt(qiv(s_hi / GAMMA_ALL)) + iv.mpf(E_all) / iv.sqrt(iv.mpf(na))).b
        assert ub < mpmath.mpf("2.846")
        if ub > tail_all:
            tail_all = ub

    B_asym = karamata_B(RHO_ASYM_B, Fraction(1) + DELTA_Q)
    E_asym = (iv.mpf(B_asym) - iv.sqrt(qiv(DELTA_Q / GAMMA_ASYM)) * iv.mpf(x_del)).b
    T0_asym = invert_H_diag_ub(qiv(RHO_ASYM_B[0]), x0_hi, iters=60)
    C_asym = (iv.mpf(T0_asym) * iv.sqrt(qiv(RHO_ASYM_B[0] / GAMMA_ASYM))).b
    assert C_asym < mpmath.mpf("2.7936") and E_asym < mpmath.mpf("1.11")

    s_start = RHO_ASYM_B[0] - Fraction(1, 401)
    for k in range(30):
        sa = s_start + (RHO_ASYM_B[0] - s_start) * Fraction(k, 30)
        sb = s_start + (RHO_ASYM_B[0] - s_start) * Fraction(k + 1, 30)
        T_sa = invert_H_diag_ub(qiv(sa), x0_hi, iters=42)
        assert (iv.mpf(T_sa) * iv.sqrt(qiv(sb / GAMMA_ASYM))).b < mpmath.mpf("2.794")

    rect = {}
    for ln, ld in [(1, 1), (3, 2), (2, 1), (3, 1), (5, 1), (10, 1)]:
        T_l = invert_H_diag_ub(qiv(RHO_ASYM_B[0] / Fraction(ln, ld)), x0_hi, iters=50)
        C_l = (iv.mpf(T_l) * iv.sqrt(qiv(RHO_ASYM_B[0] / GAMMA_ASYM))).b
        rect[f"{ln}/{ld}"] = mpmath.nstr(C_l, 10)

    out = {
        "backend": f"mpmath.iv {mpmath.__version__} (dps={iv.dps})",
        "elapsed_seconds": round(time.monotonic() - t0, 2),
        "cells_1d": cells_1d,
        "reg1_cells": reg1_cells,
        "reg2_iib_cells": iib_cells,
        "reg3_cells": reg3_cells,
        "reg3_Hge1_cells": reg3_Hge1,
        "reg3_min_R2D_over_ab": mpmath.nstr(reg3_min_res, 8),
        "thm1_peak_n": peak_n,
        "thm1_peak_Dn_ub": mpmath.nstr(peak_Dn, 10),
        "thm1_tail_ge_121_ub": mpmath.nstr(tail_all, 10),
        "thm2_C_asym_ub": mpmath.nstr(C_asym, 10),
        "thm2_net_err_ub": mpmath.nstr(E_asym, 10),
        "thm3_rect": rect,
        "status": "INDEPENDENT_MPMATH_IV_REPLICATION_PASSED",
    }
    out_path = pathlib.Path(__file__).resolve().parent.parent / "results" / "c10c_mpmath_replication.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
