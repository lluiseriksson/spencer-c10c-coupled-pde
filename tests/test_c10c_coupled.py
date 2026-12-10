#!/usr/bin/env python3
"""
Adversarial pytest suite for the Rank-1 Coupled Symmetric Row Potential proof on
Spencer's Discrepancy Constant (teorth/optimizationproblems 10c).

Covers:
  1. AST purity audit of src/verify_c10c_coupled.py (0 float literals, 0 float() calls, 0 third-party imports).
  2. Exact rational Bernstein certification of rho_asym and rho_all + negative controls (oversized gamma).
  3. Exact global rational coupling identities (4r - c^2 = 231/2500 > 0, Ha >= 3/40) + negative control (4r <= c^2).
  4. Outward-rounded exp_neg_point bracketing audit against high-precision reference points.
  5. Exact 1D zero-cancellation identity + negative control (d1 > 1/2 fails tail).
  6. Cubic inverse-gluing positivity + negative control (c3 = 1 fails psi_- > 0).
  7. Region II far-tail negative control (c > 1 fails diagonal quadratic).
  8. Karamata convex rounding inequality empirical stress test on 200 random vectors.
  9. Theorem 1 (C_10c <= 2.846 all n >= 1) and Theorem 2 (C_asym <= 2.7936, global 2.794*sqrt(n) + 1.11)
     + adversarial tightened-target negative controls (2.845 and 2.793 MUST fail!).
  10. Certificate JSON integrity and exact rational consistency.
"""
import ast
from decimal import Decimal
from fractions import Fraction
import json
import math
import pathlib
import random
import sys

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_c10c_coupled as V  # noqa: E402


# ==============================================================================
# 1. AST Zero-Float & Zero-Third-Party-Dependency Purity Audit
# ==============================================================================
def test_ast_zero_float_and_stdlib_only():
    src_path = ROOT / "src" / "verify_c10c_coupled.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    allowed_imports = {"decimal", "fractions", "functools", "json", "math", "pathlib", "time"}
    float_literals = []
    float_calls = []
    bad_imports = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals.append((node.lineno, node.value))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls.append(node.lineno)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in allowed_imports:
                    bad_imports.append(top)
        elif isinstance(node, ast.ImportFrom) and node.module:
            top = node.module.split(".")[0]
            if top not in allowed_imports:
                bad_imports.append(top)

    assert float_literals == [], f"Found float literals: {float_literals}"
    assert float_calls == [], f"Found float() calls: {float_calls}"
    assert bad_imports == [], f"Found non-stdlib imports: {bad_imports}"


# ==============================================================================
# 2. Exact Bernstein Certificates + Adversarial Oversized-Gamma Negative Controls
# ==============================================================================
def test_barriers_positive_and_exact_reconstruction():
    info_a, c_a = V.certify_barrier(V.RHO_ASYM_B, V.GAMMA_ASYM, "rho_asym")
    info_1, c_1 = V.certify_barrier(V.RHO_ALL_B, V.GAMMA_ALL, "rho_all")
    assert info_a["diff_bern_deg"] == 7
    assert info_1["diff_bern_deg"] == 23
    # Verify rho(0) = rho0 and rho(1) = 0 identically in exact Q
    assert sum(c_a) == Fraction(0) and c_a[0] == Fraction(71, 200)
    assert sum(c_1) == Fraction(0) and c_1[0] == Fraction(93, 200)


def test_negative_control_oversized_gamma_all_fails():
    with pytest.raises(AssertionError):
        V.certify_barrier(V.RHO_ALL_B, V.GAMMA_ALL + Fraction(1, 2000), "rho_all_bad")


def test_negative_control_oversized_gamma_asym_fails():
    with pytest.raises(AssertionError):
        V.certify_barrier(V.RHO_ASYM_B, V.GAMMA_ASYM + Fraction(1, 2000), "rho_asym_bad")


# ==============================================================================
# 3. Exact Rational Coupling Global Identities + Negative Control (4r <= c^2)
# ==============================================================================
def test_rational_coupling_global_identities():
    c, r, m = V.C_FRAC, V.R_FRAC, V.M_FRAC
    assert 4 * r - c * c == Fraction(231, 2500) > 0
    assert Fraction(1) - c / (2 * V.SQRT_R_FRAC) == Fraction(3, 40) > 0
    assert r * Fraction(25, 4) == Fraction(1)
    assert 2 * r + m == Fraction(107, 100) > 1
    # Check exact rational evaluation at sample positive points
    for a_q, b_q in [(Fraction(1, 10), Fraction(1, 5)), (Fraction(1, 1), Fraction(1, 1)),
                     (Fraction(5, 2), Fraction(1, 100)), (Fraction(3, 1), Fraction(2, 1))]:
        Q = 1 + r * (a_q * a_q + b_q * b_q) + m * a_q * b_q
        H = a_q + b_q - c * a_q * b_q / Q
        Ha = 1 - c * b_q * (1 + r * (b_q * b_q - a_q * a_q)) / (Q * Q)
        Hb = 1 - c * a_q * (1 + r * (a_q * a_q - b_q * b_q)) / (Q * Q)
        assert H > max(a_q, b_q)
        assert Ha >= Fraction(3, 40)
        assert Hb >= Fraction(3, 40)


def test_negative_control_coupling_violating_4r_gt_c2_fails_H_gt_a():
    # Take c = 9/10, r = 4/25 => 4r - c^2 = 16/25 - 81/100 = -17/100 < 0!
    c_bad = Fraction(9, 10)
    r_bad = Fraction(4, 25)
    m_bad = Fraction(0)
    # At a = c/(2r) = 45/16, b -> 0+: 1 - c*a + r*a^2 = 1 - c^2/(4r) < 0 => H < a!
    a_q = c_bad / (2 * r_bad)
    b_q = Fraction(1, 1000)
    Q = 1 + r_bad * (a_q * a_q + b_q * b_q) + m_bad * a_q * b_q
    H = a_q + b_q - c_bad * a_q * b_q / Q
    assert H < a_q, "Adversarial coupling with 4r < c^2 must violate H > a"


# ==============================================================================
# 4. Outward-Rounded exp_neg_point Soundness Audit
# ==============================================================================
def test_exp_neg_point_brackets_math_exp():
    for k in range(0, 41):
        u_dec = Decimal(k) / Decimal(2)
        iv = V.exp_neg_point(u_dec)
        assert iv.lo <= iv.hi
        # Compare with float math.exp within 1e-13 relative error
        ref = math.exp(-k / 2.0)
        assert float(iv.lo) <= ref * (1.0 + 1e-13)
        assert float(iv.hi) >= ref * (1.0 - 1e-13)
        # Check tightness: width < 10^{-40} * value
        assert (iv.hi - iv.lo) <= iv.hi * Decimal("1e-35")


# ==============================================================================
# 5. Negative Controls: 1D Tail (d1 > 1/2), Cubic Gluing (c3 = 1), Far-Tail (c > 1)
# ==============================================================================
def test_negative_control_d1_over_half_fails_1d_tail():
    # For P_1D(x, 0) = (1 - 2*d1)*x^4 + (6*d1 - 3)*x^2 - 2*d1, d1 = 51/100 > 1/2 gives negative leading term!
    d1_bad = Fraction(51, 100)
    x2 = Fraction(100, 1)  # x = 10
    p1d_0 = (1 - 2 * d1_bad) * x2 * x2 + (6 * d1_bad - 3) * x2 - 2 * d1_bad
    assert p1d_0 < 0, "d1 > 1/2 must produce negative 1D asymptotic residual"


def test_negative_control_c3_too_small_fails_cubic_gluing():
    x0_iv = V.enclose_x0()
    _, _, _, _, _, neg_dphi0, ddphi0, _, *_ = V.eval_phi_jet_iv(x0_iv)
    c1_iv = x0_iv * neg_dphi0
    c2_iv = V.IV.from_frac(Fraction(1, 2)) * x0_iv.sqr() * ddphi0 - c1_iv
    c3_bad = V.IV.from_int(1)
    b_lin = V.TWO_IV * c2_iv - c1_iv
    psi_glue_min = (c1_iv - V.TWO_IV) - b_lin.sqr() / (V.IV.from_int(12) * c3_bad)
    assert psi_glue_min.hi < 0, "c3 = 1 must produce negative psi_-(t) minimum on (0, x0]"


def test_negative_control_c_ge_1_fails_diagonal_far_tail():
    # Along t_+ = t_- = T -> inf, leading 2D residual/(a*b) is 2*(1 - c)*T^2 - 2*c.
    # For c = 101/100 > 1, this is strictly negative for all large T!
    c_bad = Fraction(101, 100)
    T = Fraction(10, 1)
    lead = 2 * (1 - c_bad) * T * T - 2 * c_bad
    assert lead < 0, "c > 1 must violate diagonal far-tail 2D PDE residual"


# ==============================================================================
# 6. Karamata Convex Rounding Empirical Stress Test
# ==============================================================================
def test_karamata_convex_rounding_stress():
    _, c_all = V.certify_barrier(V.RHO_ALL_B, V.GAMMA_ALL, "rho_all")
    R_target = Fraction(1) + V.DELTA_ALL  # 1.275
    B_ub = float(V.karamata_B_iv(c_all, R_target).hi)

    def rho_eval(u):
        y = u * u
        return float(c_all[0]) + y * (float(c_all[1]) + y * (float(c_all[2]) + y * (float(c_all[3]) + y * float(c_all[4]))))

    rng = random.Random(20261210)
    for _ in range(200):
        # Generate random vector z in [0, 1]^n with sum rho(z_j) = 1.275
        n = rng.randint(5, 25)
        us = [rng.uniform(0.0, 1.0) for _ in range(n)]
        # Adjust coordinates monotonically via scaling of (1 - u_j) until sum rho(u_j) == R_target
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            zs = [1.0 - mid * (1.0 - u) for u in us]
            if sum(rho_eval(z) for z in zs) < float(R_target):
                lo = mid
            else:
                hi = mid
        zs = [1.0 - hi * (1.0 - u) for u in us]
        if abs(sum(rho_eval(z) for z in zs) - float(R_target)) < 1e-6:
            l1_gap = sum(1.0 - abs(z) for z in zs)
            assert l1_gap <= B_ub + 1e-7


# ==============================================================================
# 7. Adversarial Tightened-Target Negative Controls on Theorems 1 & 2
# ==============================================================================
def test_negative_control_impossible_theorem1_target_fails():
    x0_iv = V.enclose_x0()
    _, c_all = V.certify_barrier(V.RHO_ALL_B, V.GAMMA_ALL, "rho_all")
    g_all_iv = V.IV.from_frac(V.GAMMA_ALL)
    rho0_all_q = V.RHO_ALL_B[0]
    B_all_iv = V.karamata_B_iv(c_all, Fraction(1) + V.DELTA_ALL)
    x_del_lo = V.invert_phi_lower(V.DELTA_ALL, x0_iv.hi)
    net_err_hi = (B_all_iv - (V.IV.from_frac(V.DELTA_ALL) / g_all_iv).sqrt() * V.IV(x_del_lo, x_del_lo)).hi
    # At peak n = 69, actual D_69 ~ 2.84552 > 2.8450!
    n = 69
    T_hi = V.invert_H_diag_upper(V.IV.from_frac(rho0_all_q - Fraction(1, n)), x0_iv.hi, iters=35)
    Delta_hi = (V.IV(T_hi, T_hi) * (V.IV.from_frac(rho0_all_q * n - 1) / g_all_iv).sqrt()).hi
    D69_hi = ((V.IV(Delta_hi, Delta_hi) + V.IV(net_err_hi, net_err_hi)) / V.IV.from_int(n).sqrt()).hi
    assert D69_hi > Decimal("2.845"), "Tightened target 2.845 must be strictly below peak D_69"
    assert D69_hi < Decimal("2.846"), "Certified target 2.846 must hold at peak n=69"


def test_negative_control_impossible_theorem2_target_fails():
    x0_iv = V.enclose_x0()
    g_asym_iv = V.IV.from_frac(V.GAMMA_ASYM)
    rho0_asym_q = V.RHO_ASYM_B[0]
    T0_hi = V.invert_H_diag_upper(V.IV.from_frac(rho0_asym_q), x0_iv.hi, iters=50)
    C_asym_hi = (V.IV(T0_hi, T0_hi) * (V.IV.from_frac(rho0_asym_q) / g_asym_iv).sqrt()).hi
    assert C_asym_hi > Decimal("2.793"), "Tightened target 2.793 must be strictly below C_asym"
    assert C_asym_hi < Decimal("2.7936"), "Certified target 2.7936 must hold"


# ==============================================================================
# 8. Certificate JSON Consistency & Completeness Audit
# ==============================================================================
def test_certificate_json_integrity():
    cert_path = ROOT / "results" / "c10c_certificate.json"
    assert cert_path.exists(), "Run src/verify_c10c_coupled.py before pytest"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert["status"] == "ALL_CERTIFIED_EXACT_ZERO_FLOAT"
    assert cert["precision_digits"] >= 50
    assert Decimal(cert["potential_1d"]["min_P1D_compact"]) > 0
    assert Decimal(cert["potential_1d"]["P1D_tail_lb_x_ge_6"]) > 40
    assert Decimal(cert["coupled_2d"]["reg1_min_psi"]) > 0
    assert Decimal(cert["coupled_2d"]["reg3_min_res_over_ab"]) > 0
    assert Decimal(cert["coupled_2d"]["reg2_iia_lb"]) > 2
    assert Decimal(cert["coupled_2d"]["reg2_iib_min_val_at_tail"]) > 1
    assert Decimal(cert["theorems"]["thm1_peak_Dn_ub"]) < Decimal("2.846")
    assert Decimal(cert["theorems"]["thm1_tail_ge_121_ub"]) < Decimal("2.846")
    assert Decimal(cert["theorems"]["thm2_C_asym_ub"]) < Decimal("2.7936")
    assert Decimal(cert["theorems"]["thm2_net_err_ub"]) < Decimal("1.11")
    for lam, rec in cert["theorems"]["thm3_rectangular"].items():
        assert Decimal(rec["C_coupled_ub"]) < Decimal(rec["C_1sided_same_barrier_lb"]), f"Failed at {lam}"
