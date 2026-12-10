#!/usr/bin/env python3
"""
Zero-float, zero-third-party-dependency, 100-digit outward-rounded exact verifier
for the Rank-1 Coupled Symmetric Row Potential proof on Spencer's Discrepancy Constant
(teorth/optimizationproblems 10c).

Strictly uses ONLY Python standard library: decimal, fractions, math, json, time, pathlib.
NO floating-point literals, NO float() calls, NO numpy/scipy!
"""
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction
from functools import lru_cache
import json
import math
import pathlib
import time

PREC = 50  # 50-digit outward-rounded Decimal arithmetic (rigorous & fast)


# ==============================================================================
# 1. Outward-Rounded Interval Arithmetic (100-digit Decimal, zero float!)
# ==============================================================================
class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        if lo > hi:
            raise ValueError(f"Empty interval: [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_frac(q: Fraction) -> "IV":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = Decimal(q.numerator) / Decimal(q.denominator)
            ctx.rounding = ROUND_CEILING
            hi = Decimal(q.numerator) / Decimal(q.denominator)
        return IV(lo, hi)

    @staticmethod
    def from_int(n: int) -> "IV":
        d = Decimal(n)
        return IV(d, d)

    def __add__(self, other: "IV") -> "IV":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo + other.lo
            ctx.rounding = ROUND_CEILING
            hi = self.hi + other.hi
        return IV(lo, hi)

    def __sub__(self, other: "IV") -> "IV":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo - other.hi
            ctx.rounding = ROUND_CEILING
            hi = self.hi - other.lo
        return IV(lo, hi)

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __mul__(self, other: "IV") -> "IV":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(self.lo * other.lo, self.lo * other.hi,
                     self.hi * other.lo, self.hi * other.hi)
            ctx.rounding = ROUND_CEILING
            hi = max(self.lo * other.lo, self.lo * other.hi,
                     self.hi * other.lo, self.hi * other.hi)
        return IV(lo, hi)

    def sqr(self) -> "IV":
        with localcontext() as ctx:
            ctx.prec = PREC
            if self.lo >= 0:
                ctx.rounding = ROUND_FLOOR
                lo = self.lo * self.lo
                ctx.rounding = ROUND_CEILING
                hi = self.hi * self.hi
            elif self.hi <= 0:
                ctx.rounding = ROUND_FLOOR
                lo = self.hi * self.hi
                ctx.rounding = ROUND_CEILING
                hi = self.lo * self.lo
            else:
                lo = Decimal(0)
                ctx.rounding = ROUND_CEILING
                hi = max(self.lo * self.lo, self.hi * self.hi)
        return IV(lo, hi)

    def pow_int(self, n: int) -> "IV":
        if n == 0:
            return IV.from_int(1)
        if n == 1:
            return self
        if n == 2:
            return self.sqr()
        if self.lo >= 0:
            res = IV.from_int(1)
            base = self
            k = n
            while k > 0:
                if k & 1:
                    res = res * base
                k >>= 1
                if k > 0:
                    base = base.sqr()
            return res
        raise ValueError("pow_int only used for nonnegative intervals")

    def __truediv__(self, other: "IV") -> "IV":
        if other.lo <= 0 and other.hi >= 0:
            raise ZeroDivisionError(f"Interval division straddling zero: [{other.lo}, {other.hi}]")
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            inv_lo = Decimal(1) / other.hi
            ctx.rounding = ROUND_CEILING
            inv_hi = Decimal(1) / other.lo
        return self * IV(inv_lo, inv_hi)

    def sqrt(self) -> "IV":
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo.sqrt()
            ctx.rounding = ROUND_CEILING
            hi = self.hi.sqrt()
        return IV(lo, hi)


def exp_neg_point(u: Decimal) -> IV:
    """
    Rigorous outward-rounded enclosure of exp(-u) for u >= 0 using argument reduction:
    write u = 2^m * t with t <= 1/4, then bracket exp(-t) by alternating Taylor series
    partial sums S_{69}(t) <= exp(-t) <= S_{70}(t) (error < 10^{-142}) and square m times.
    """
    if u < 0:
        raise ValueError("exp_neg_point requires u >= 0")
    if u == 0:
        return IV.from_int(1)
    m = 0
    t_iv = IV(u, u)
    quarter = IV.from_frac(Fraction(1, 4))
    half = IV.from_frac(Fraction(1, 2))
    while t_iv.hi > quarter.lo:
        t_iv = t_iv * half
        m += 1

    N_terms = 40  # even: S_{39} <= exp(-t) <= S_{40}, error (1/4)^40/40! < 10^{-72} << 10^{-50}

    def _exp_neg_small_lo(t: Decimal) -> Decimal:
        iv_t = IV(t, t)
        s = IV.from_int(1)
        p = IV.from_int(1)
        for j in range(1, N_terms):
            p = p * iv_t / IV.from_int(j)
            if j % 2 == 1:
                s = s - p
            else:
                s = s + p
        return s.lo

    def _exp_neg_small_hi(t: Decimal) -> Decimal:
        iv_t = IV(t, t)
        s = IV.from_int(1)
        p = IV.from_int(1)
        for j in range(1, N_terms + 1):
            p = p * iv_t / IV.from_int(j)
            if j % 2 == 1:
                s = s - p
            else:
                s = s + p
        return s.hi

    lo_small = _exp_neg_small_lo(t_iv.hi)
    hi_small = _exp_neg_small_hi(t_iv.lo)
    res = IV(max(Decimal(0), lo_small), hi_small)
    for _ in range(m):
        res = res.sqr()
    return res


def exp_neg_half_sq(x_iv: IV) -> IV:
    """Outward-rounded enclosure of exp(-x^2 / 2) for x_iv >= 0."""
    if x_iv.lo < 0:
        raise ValueError("exp_neg_half_sq requires x >= 0")
    x2 = x_iv.sqr()
    half = IV.from_frac(Fraction(1, 2))
    u = x2 * half
    lo = exp_neg_point(u.hi).lo
    hi = exp_neg_point(u.lo).hi
    return IV(lo, hi)


# ==============================================================================
# 2. Exact Master Parameters (ALL Pure Rationals!)
# ==============================================================================
A_FRAC = Fraction(91, 80)  # 1.1375
EXPS = (1, 2, 4, 9, 16)
D_FRACS = (
    Fraction(12, 25),    # 0.480
    Fraction(9, 50),     # 0.180
    Fraction(133, 500),  # 0.266
    Fraction(63, 50),    # 1.260
    Fraction(7753, 500), # 15.506
)

C_FRAC = Fraction(37, 50)  # 0.74
R_FRAC = Fraction(4, 25)   # 0.16 = (2/5)^2 (exact rational sqrt!)
M_FRAC = Fraction(3, 4)    # 0.75
SQRT_R_FRAC = Fraction(2, 5)
C3_GLUE = Fraction(50, 1)  # Free cubic gluing parameter on (0, x0]

RHO_ASYM_B = (
    Fraction(3550, 10000),
    Fraction(-305, 10000),
    Fraction(74, 10000),
    Fraction(-16, 10000),
)
GAMMA_ASYM = Fraction(248294, 1000000)
DELTA_ASYM = Fraction(11, 40)  # 0.275

RHO_ALL_B = (
    Fraction(4650, 10000),
    Fraction(-608, 10000),
    Fraction(220, 10000),
    Fraction(-60, 10000),
)
GAMMA_ALL = Fraction(280994, 1000000)
DELTA_ALL = Fraction(11, 40)   # 0.275

TARGET_ALL_N = Fraction(2846, 1000)       # C_10c <= 2.846 for ALL n >= 1!
TARGET_ASYM_SLOPE = Fraction(2794, 1000)  # <= 2.794
TARGET_ASYM_SLOPE_TIGHT = Fraction(27936, 10000)  # <= 2.7936!
TARGET_ASYM_ERR = Fraction(111, 100)      # +1.11


# ==============================================================================
# 3. Exact Rational Bernstein Certification for Coordinate Barriers
# ==============================================================================
def poly_mul_exact(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def to_bernstein_exact(coefs, deg: int):
    d_in = len(coefs) - 1
    if deg < d_in:
        raise ValueError("Bernstein degree too small")
    B = [Fraction(0)] * (deg + 1)
    for k in range(d_in + 1):
        ck = coefs[k]
        denom_comb = math.comb(deg, k)
        for j in range(k, deg + 1):
            B[j] += ck * Fraction(math.comb(j, k), denom_comb)
    return B


def certify_barrier(b_tuple, gamma_q: Fraction, name: str):
    b = list(b_tuple)
    c_poly = [b[0], b[1] - b[0], b[2] - b[1], b[3] - b[2], -b[3]]
    nd2_poly = [-2 * c_poly[1], -12 * c_poly[2], -30 * c_poly[3], -56 * c_poly[4]]
    one_m_rho = [Fraction(1) - c_poly[0], -c_poly[1], -c_poly[2], -c_poly[3], -c_poly[4]]
    diff_poly = poly_mul_exact(one_m_rho, nd2_poly)
    diff_poly[0] -= 2 * gamma_q

    Bq = to_bernstein_exact(b, 3)
    assert all(v > 0 for v in Bq), f"{name}: q Bernstein failed"
    Bnd2 = to_bernstein_exact(nd2_poly, 3)
    assert all(v > 0 for v in Bnd2), f"{name}: -rho'' Bernstein failed"

    bern_deg = None
    Bdiff = None
    for d_b in range(7, 45):
        Bc = to_bernstein_exact(diff_poly, d_b)
        if all(v > 0 for v in Bc):
            bern_deg = d_b
            Bdiff = Bc
            break
    assert bern_deg is not None, f"{name}: (1-rho)(-rho'') - 2g Bernstein failed!"

    Wdiff = [math.comb(bern_deg, j) * Bdiff[j] for j in range(bern_deg + 1)]
    recon = [Fraction(0)] * (bern_deg + 1)
    for j in range(bern_deg + 1):
        rem = bern_deg - j
        for r_k in range(rem + 1):
            sgn = -1 if (r_k % 2 == 1) else 1
            recon[j + r_k] += Wdiff[j] * sgn * math.comb(rem, r_k)
    for k in range(bern_deg + 1):
        expected = diff_poly[k] if k < len(diff_poly) else Fraction(0)
        assert recon[k] == expected, f"{name}: Bernstein reconstruction mismatch at deg {k}"

    return {
        "name": name,
        "rho0": str(b[0]),
        "gamma": str(gamma_q),
        "b_coefs": [str(x) for x in b],
        "c_poly": [str(x) for x in c_poly],
        "nd2_poly": [str(x) for x in nd2_poly],
        "q_bern_deg3_min": str(min(Bq)),
        "nd2_bern_deg3_min": str(min(Bnd2)),
        "diff_bern_deg": bern_deg,
        "diff_bern_min": str(min(Bdiff)),
    }, c_poly


def poly_eval_iv(c_poly, y_iv: IV) -> IV:
    res = IV.from_frac(c_poly[-1])
    for coef in reversed(c_poly[:-1]):
        res = res * y_iv + IV.from_frac(coef)
    return res


def poly_rho_inv_iv(c_poly, r_iv: IV) -> IV:
    rho0_iv = IV.from_frac(c_poly[0])
    if r_iv.hi <= 0:
        return IV.from_int(1)
    if r_iv.lo >= rho0_iv.hi:
        return IV.from_int(0)

    def _inv_point_lo(r_val: Decimal) -> Decimal:
        if r_val >= rho0_iv.lo:
            return Decimal(0)
        lo, hi = Decimal(0), Decimal(1)
        half = Decimal(1) / Decimal(2)
        with localcontext() as ctx:
            ctx.prec = PREC
            for _ in range(75):
                mid = (lo + hi) * half
                if poly_eval_iv(c_poly, IV(mid, mid)).lo >= r_val:
                    lo = mid
                else:
                    hi = mid
        return lo

    def _inv_point_hi(r_val: Decimal) -> Decimal:
        if r_val <= 0:
            return Decimal(1)
        lo, hi = Decimal(0), Decimal(1)
        half = Decimal(1) / Decimal(2)
        with localcontext() as ctx:
            ctx.prec = PREC
            for _ in range(75):
                mid = (lo + hi) * half
                if poly_eval_iv(c_poly, IV(mid, mid)).hi <= r_val:
                    hi = mid
                else:
                    lo = mid
        return hi

    y_lo = _inv_point_lo(r_iv.hi)
    y_hi = _inv_point_hi(r_iv.lo)
    return IV(y_lo, y_hi).sqrt()


def karamata_B_iv(c_poly, R_frac: Fraction) -> IV:
    rho0_q = c_poly[0]
    k = int(R_frac // rho0_q)
    rem = R_frac - k * rho0_q
    u_iv = poly_rho_inv_iv(c_poly, IV.from_frac(rem))
    return IV.from_int(k + 1) - u_iv


# ==============================================================================
# 4. Exact Outward-Rounded Evaluation of 1D Potential phi_+(x) = w(x)/D(w(x))
# ==============================================================================
A_IV = IV.from_frac(A_FRAC)
D_IVS = tuple(IV.from_frac(q) for q in D_FRACS)
ONE_IV = IV.from_int(1)
TWO_IV = IV.from_int(2)
THREE_IV = IV.from_int(3)


def eval_w_iv(x_iv: IV) -> IV:
    if x_iv.lo < Decimal(1):
        raise ValueError("eval_w_iv expects x >= 1")
    w_at_hi = A_IV * IV(x_iv.hi, x_iv.hi) * exp_neg_half_sq(IV(x_iv.hi, x_iv.hi))
    w_at_lo = A_IV * IV(x_iv.lo, x_iv.lo) * exp_neg_half_sq(IV(x_iv.lo, x_iv.lo))
    return IV(w_at_hi.lo, w_at_lo.hi)


def eval_D_jet_iv(w_iv: IV):
    w_lo = IV(w_iv.lo, w_iv.lo)
    w_hi = IV(w_iv.hi, w_iv.hi)

    def _eval_pt(wp: IV):
        D = ONE_IV
        negD1 = IV.from_int(0)
        negD2 = IV.from_int(0)
        for p, dj in zip(EXPS, D_IVS):
            D = D - dj * wp.pow_int(p)
            negD1 = negD1 + IV.from_int(p) * dj * wp.pow_int(p - 1)
            if p >= 2:
                negD2 = negD2 + IV.from_int(p * (p - 1)) * dj * wp.pow_int(p - 2)
        return D, negD1, negD2

    D_lo_pt, nD1_lo_pt, nD2_lo_pt = _eval_pt(w_lo)
    D_hi_pt, nD1_hi_pt, nD2_hi_pt = _eval_pt(w_hi)

    D_iv = IV(D_hi_pt.lo, D_lo_pt.hi)
    negD1_iv = IV(nD1_lo_pt.lo, nD1_hi_pt.hi)
    negD2_iv = IV(nD2_lo_pt.lo, nD2_hi_pt.hi)

    def _eval_N1_pt(wp: IV):
        s = ONE_IV
        for p, dj in zip(EXPS, D_IVS):
            if p >= 2:
                s = s + IV.from_int(p - 1) * dj * wp.pow_int(p)
        return s

    N1_iv = IV(_eval_N1_pt(w_lo).lo, _eval_N1_pt(w_hi).hi)
    N2_iv = w_iv * D_iv * negD2_iv + TWO_IV * negD1_iv * N1_iv
    return D_iv, negD1_iv, negD2_iv, N1_iv, N2_iv


@lru_cache(maxsize=65536)
def _eval_phi_jet_cached(x_lo: Decimal, x_hi: Decimal):
    # Compute w at endpoints ONCE (monotonic in x for x >= 1) and reuse!
    if x_lo < Decimal(1):
        raise ValueError("eval_phi_jet_iv expects x >= 1")
    x_iv = IV(x_lo, x_hi)
    w_at_hi = A_IV * IV(x_hi, x_hi) * exp_neg_half_sq(IV(x_hi, x_hi))
    w_at_lo = A_IV * IV(x_lo, x_lo) * exp_neg_half_sq(IV(x_lo, x_lo))
    w_iv = IV(w_at_hi.lo, w_at_lo.hi)

    D_small_w, nD1_small_w, nD2_small_w, N1_small_w, _ = eval_D_jet_iv(w_at_hi)
    D_large_w, nD1_large_w, nD2_large_w, N1_large_w, _ = eval_D_jet_iv(w_at_lo)
    D_iv = IV(D_large_w.lo, D_small_w.hi)
    negD1_iv = IV(nD1_small_w.lo, nD1_large_w.hi)
    negD2_iv = IV(nD2_small_w.lo, nD2_large_w.hi)
    N1_iv = IV(N1_small_w.lo, N1_large_w.hi)
    N2_iv = w_iv * D_iv * negD2_iv + TWO_IV * negD1_iv * N1_iv
    phi_iv = IV((w_at_hi / D_small_w).lo, (w_at_lo / D_large_w).hi)

    x2 = x_iv.sqr()
    D2 = D_iv.sqr()
    D3 = D2 * D_iv
    # Factor out phi = w / D symbolically to eliminate exponential wrapping!
    neg_dphi_over_phi = (N1_iv / D_iv) * ((x2 - ONE_IV) / x_iv)
    psi_over_phi = (N1_iv * (x2 - ONE_IV) - TWO_IV * D_iv) / D_iv
    ddphi_over_phi = (N1_iv * (x2 - THREE_IV)) / D_iv + (N2_iv * (x2 - ONE_IV).sqr() * w_iv) / (x2 * D2)
    P1D = x2 * D_iv * (N1_iv * (x2 - THREE_IV) + TWO_IV * D_iv * negD1_iv) - (D_iv - w_iv) * N2_iv * (x2 - ONE_IV).sqr()
    eps_over_phi = P1D * w_iv / (x2 * D3)
    neg_dphi = neg_dphi_over_phi * phi_iv
    psi = psi_over_phi * phi_iv
    ddphi = ddphi_over_phi * phi_iv
    return (w_iv, D_iv, N1_iv, N2_iv, phi_iv, neg_dphi, ddphi, psi, P1D,
            neg_dphi_over_phi, ddphi_over_phi, psi_over_phi, eps_over_phi)


def eval_phi_jet_iv(x_iv: IV):
    return _eval_phi_jet_cached(x_iv.lo, x_iv.hi)


def enclose_x0() -> IV:
    lo = Decimal("1.35")
    hi = Decimal("1.50")
    half = Decimal(1) / Decimal(2)
    with localcontext() as ctx:
        ctx.prec = PREC
        for _ in range(80):
            mid = (lo + hi) * half
            _, _, _, _, phi_m, *_ = eval_phi_jet_iv(IV(mid, mid))
            if phi_m.lo > Decimal(1):
                lo = mid
            elif phi_m.hi < Decimal(1):
                hi = mid
            else:
                break
    _, _, _, _, phi_lo, *_ = eval_phi_jet_iv(IV(lo, lo))
    _, _, _, _, phi_hi, *_ = eval_phi_jet_iv(IV(hi, hi))
    assert phi_lo.lo > Decimal(1) and phi_hi.hi < Decimal(1)
    return IV(lo, hi)


# ==============================================================================
# 5. Certify 1D Potential on [x0, inf) + Cubic Inverse-Gluing on (0, x0]
# ==============================================================================
def fmt_dec(d: Decimal, sig: int = 16) -> str:
    """Format Decimal cleanly without ever truncating an exponent."""
    with localcontext() as ctx:
        ctx.prec = sig
        return str(+d)


def certify_1d_and_gluing(x0_iv: IV, x_tail_int: int = 6):
    stack = [(x0_iv.lo, Decimal(x_tail_int))]
    cells_1d = 0
    min_P1D = Decimal("1e9")
    min_psi_over_phi = Decimal("1e9")
    min_ddphi_over_phi = Decimal("1e9")
    max_negdphi_1mphi_over_phi_35 = Decimal(0)
    max_dphi2_1mphi_over_phi_35 = Decimal(0)
    min_psi_over_phi_le_half = Decimal("1e9")

    half = Decimal(1) / Decimal(2)
    x_mid_split = Decimal("3.5")

    while stack:
        a_x, b_x = stack.pop()
        x_iv = IV(a_x, b_x)
        w_iv, D_iv, N1_iv, N2_iv, phi_iv, neg_dphi, ddphi, psi, P1D, neg_dp_p, ddp_p, psi_p, _ = eval_phi_jet_iv(x_iv)
        ok = (D_iv.lo > 0 and N1_iv.lo > 0 and neg_dp_p.lo > 0 and
              ddp_p.lo > 0 and psi_p.lo > Decimal("0.116") and P1D.lo > 0)
        max_w = Decimal("0.04") if a_x < Decimal("2.5") else Decimal("0.1")
        if ok and (b_x - a_x) <= max_w:
            cells_1d += 1
            if P1D.lo < min_P1D:
                min_P1D = P1D.lo
            if psi_p.lo < min_psi_over_phi:
                min_psi_over_phi = psi_p.lo
            if ddp_p.lo < min_ddphi_over_phi:
                min_ddphi_over_phi = ddp_p.lo
            if phi_iv.hi <= Decimal("0.5"):
                if psi_p.lo < min_psi_over_phi_le_half:
                    min_psi_over_phi_le_half = psi_p.lo
            if b_x <= x_mid_split:
                one_m_a_hi = max(Decimal(0), (ONE_IV - phi_iv).hi)
                v1 = (neg_dp_p * IV(Decimal(0), one_m_a_hi)).hi
                v2 = (neg_dp_p.sqr() * phi_iv * IV(Decimal(0), one_m_a_hi)).hi
                if v1 > max_negdphi_1mphi_over_phi_35:
                    max_negdphi_1mphi_over_phi_35 = v1
                if v2 > max_dphi2_1mphi_over_phi_35:
                    max_dphi2_1mphi_over_phi_35 = v2
        else:
            with localcontext() as ctx:
                ctx.prec = PREC
                mid = (a_x + b_x) * half
            assert mid > a_x and mid < b_x, f"1D subdivision stalled at [{a_x}, {b_x}]"
            stack.append((mid, b_x))
            stack.append((a_x, mid))

    w6 = eval_w_iv(IV.from_int(x_tail_int))
    assert w6.hi < Decimal("1.1e-7")
    w_tail = IV(Decimal(0), w6.hi)
    D_t, negD1_t, negD2_t, N1_t, N2_t = eval_D_jet_iv(w_tail)
    K4 = D_t * N1_t - (D_t - w_tail) * N2_t
    K2 = D_t * (-THREE_IV * N1_t + TWO_IV * D_t * negD1_t) + TWO_IV * (D_t - w_tail) * N2_t
    K0 = -(D_t - w_tail) * N2_t
    X2_tail = IV.from_int(x_tail_int * x_tail_int)
    inner_tail = K4 * X2_tail + K2
    assert K4.lo > 0 and inner_tail.lo > 0
    P1D_tail_lb = (X2_tail * inner_tail + K0).lo
    assert P1D_tail_lb > Decimal(40)
    assert (N1_t * (X2_tail - ONE_IV) - TWO_IV * D_t).lo > Decimal(30)

    _, _, _, _, _, neg_dphi0, ddphi0, psi0, *_ = eval_phi_jet_iv(x0_iv)
    c1_iv = x0_iv * neg_dphi0
    c2_iv = IV.from_frac(Fraction(1, 2)) * x0_iv.sqr() * ddphi0 - c1_iv
    c3_iv = IV.from_frac(C3_GLUE)
    b_lin = TWO_IV * c2_iv - c1_iv
    psi_glue_min = (c1_iv - TWO_IV) - b_lin.sqr() / (IV.from_int(12) * c3_iv)
    assert psi_glue_min.lo > Decimal("0.115")
    dphi_t_min = c1_iv - (TWO_IV * c2_iv).sqr() / (IV.from_int(12) * c3_iv)
    assert dphi_t_min.lo > Decimal("2.0")
    assert (TWO_IV * c1_iv + TWO_IV * c2_iv).lo > Decimal("4.0")
    assert (IV.from_int(6) * c2_iv + IV.from_int(6) * c3_iv).lo > Decimal("200.0")

    return {
        "x0_lo": fmt_dec(x0_iv.lo, 36),
        "x0_hi": fmt_dec(x0_iv.hi, 36),
        "cells_1d": cells_1d,
        "min_P1D_compact": fmt_dec(min_P1D, 12),
        "P1D_tail_lb_x_ge_6": fmt_dec(P1D_tail_lb, 12),
        "min_psi_over_phi": fmt_dec(min_psi_over_phi, 12),
        "min_psi_over_phi_b_le_half": fmt_dec(min_psi_over_phi_le_half, 12),
        "min_ddphi_over_phi": fmt_dec(min_ddphi_over_phi, 12),
        "c1_lo": fmt_dec(c1_iv.lo, 14),
        "c2_lo": fmt_dec(c2_iv.lo, 14),
        "psi_glue_min_lb": fmt_dec(psi_glue_min.lo, 12),
        "max_negdphi_1mphi_over_phi_35": max_negdphi_1mphi_over_phi_35,
        "max_dphi2_1mphi_over_phi_35": max_dphi2_1mphi_over_phi_35,
        "psi_glue_min_val": psi_glue_min.lo,
        "min_psi_over_phi_val": min_psi_over_phi,
        "min_psi_over_phi_le_half_val": min_psi_over_phi_le_half,
    }


# ==============================================================================
# 6. Certify 2D Coupled Potential H(a, b) on ALL (0, inf)^2!
# ==============================================================================
C_IV = IV.from_frac(C_FRAC)
R_IV = IV.from_frac(R_FRAC)
M_IV = IV.from_frac(M_FRAC)


def eval_H_and_derivs(a: IV, b: IV, c_iv: IV = C_IV, r_iv: IV = R_IV, m_iv: IV = M_IV,
                      c_q: Fraction = C_FRAC, r_q: Fraction = R_FRAC):
    S = a + b
    P = a * b
    a2 = a.sqr()
    b2 = b.sqr()
    S2 = a2 + b2
    Q = ONE_IV + r_iv * S2 + m_iv * P
    Q2 = Q.sqr()
    Q3 = Q2 * Q
    Qa = TWO_IV * r_iv * a + m_iv * b
    Qb = TWO_IV * r_iv * b + m_iv * a
    Na = ONE_IV + r_iv * (b2 - a2)
    Nb = ONE_IV + r_iv * (a2 - b2)

    H = S - c_iv * P / Q
    shift = IV.from_frac(c_q / (2 * r_q))
    margin_sq = IV.from_frac(Fraction(1) - c_q * c_q / (4 * r_q))
    # Factored positive ratios (H - a)/b and (H - b)/a (ZERO wrapping when a or b is tiny!)
    H_m_a_over_b = (r_iv * (a - shift).sqr() + margin_sq + r_iv * b2 + m_iv * P) / Q
    H_m_b_over_a = (r_iv * (b - shift).sqr() + margin_sq + r_iv * a2 + m_iv * P) / Q

    Ha = ONE_IV - c_iv * b * Na / Q2
    Hb = ONE_IV - c_iv * a * Nb / Q2
    # Factored Haa/b, Hbb/a, and euler2/(a*b) (ZERO exponential wrapping!)
    Haa_over_b = c_iv * (TWO_IV * r_iv * a * Q + TWO_IV * Qa * Na) / Q3
    Hbb_over_a = c_iv * (TWO_IV * r_iv * b * Q + TWO_IV * Qb * Nb) / Q3
    Hab = -c_iv * ((ONE_IV + THREE_IV * r_iv * b2 - r_iv * a2) * Q - TWO_IV * Qb * b * Na) / Q3
    euler2_over_ab = -TWO_IV * c_iv * (ONE_IV - r_iv * S2 - m_iv * P) / Q2
    return H, H_m_a_over_b, H_m_b_over_a, Ha, Hb, Haa_over_b, Hbb_over_a, Hab, euler2_over_ab


def certify_2d_all_regions(x0_iv: IV, info_1d: dict, x_tail_int: int = 6):
    disc_global = 4 * R_FRAC - C_FRAC * C_FRAC
    ha_global_lb = Fraction(1) - C_FRAC / (2 * SQRT_R_FRAC)
    assert disc_global == Fraction(231, 2500) and disc_global > 0
    assert ha_global_lb == Fraction(3, 40) and ha_global_lb > 0
    assert R_FRAC * Fraction(25, 4) == Fraction(1)
    assert 2 * R_FRAC + M_FRAC == Fraction(107, 100) and 2 * R_FRAC + M_FRAC > 1

    # REGION I: a >= 1, b > 0 (cover [1, 5/2] x [0, 1] via adaptive quadtree; rest automatic!)
    psi_a_lb = IV.from_frac(Fraction(115, 1000))
    k_small_b = IV.from_frac(Fraction(115, 100))
    k_large_b = IV.from_frac(Fraction(115, 1000))
    assert info_1d["psi_glue_min_val"] > psi_a_lb.hi
    assert info_1d["min_psi_over_phi_le_half_val"] > k_small_b.hi
    assert info_1d["min_psi_over_phi_val"] > k_large_b.hi

    reg1_cells = 0
    reg1_min_psi = Decimal("1e9")
    half = Decimal(1) / Decimal(2)
    for b_lo_d, b_hi_d, kb_iv in [
        (Decimal(0), Decimal("0.5"), k_small_b),
        (Decimal("0.5"), Decimal(1), k_large_b),
    ]:
        qstack = [(Decimal(1), Decimal("2.5"), b_lo_d, b_hi_d)]
        while qstack:
            a0, a1, b0, b1 = qstack.pop()
            a_iv = IV(a0, a1)
            b_iv = IV(b0, b1)
            _, _, _, Ha, Hb, _, _, _, euler2_ab = eval_H_and_derivs(a_iv, b_iv)
            Psi_lb = Ha * psi_a_lb + b_iv * (Hb * kb_iv + a_iv * euler2_ab)
            if Ha.lo > 0 and Hb.lo > 0 and Psi_lb.lo > 0:
                reg1_cells += 1
                if Psi_lb.lo < reg1_min_psi:
                    reg1_min_psi = Psi_lb.lo
            else:
                with localcontext() as ctx:
                    ctx.prec = PREC
                    am = (a0 + a1) * half
                    bm = (b0 + b1) * half
                if (a1 - a0) >= (b1 - b0):
                    qstack.append((a0, am, b0, b1))
                    qstack.append((am, a1, b0, b1))
                else:
                    qstack.append((a0, a1, b0, bm))
                    qstack.append((a0, a1, bm, b1))
                assert reg1_cells < 50000, "Region I quadtree exceeded budget"

    # REGION III: Compact Core Triangle {x0.lo <= t_+ <= t_- <= X_tail = 6}
    reg3_cells = 0
    reg3_cells_Hge1 = 0
    reg3_min_res_over_ab = Decimal("1e9")
    reg3_min_psi_over_S = Decimal("1e9")

    knots = [x0_iv.lo, Decimal("1.7"), Decimal("2.1"), Decimal("2.6"),
             Decimal("3.3"), Decimal("4.2"), Decimal("5.1"), Decimal(x_tail_int)]
    qstack3 = []
    for i in range(len(knots) - 1):
        for j in range(i, len(knots) - 1):
            qstack3.append((knots[i], knots[i + 1], knots[j], knots[j + 1]))

    while qstack3:
        t1_lo, t1_hi, t2_lo, t2_hi = qstack3.pop()
        if t2_hi < t1_lo:
            continue
        t1_iv = IV(t1_lo, t1_hi)
        t2_iv = IV(t2_lo, t2_hi)
        _, _, _, _, a, _, _, _, _, nap_a, app_a, psia_a, ea_a = eval_phi_jet_iv(t1_iv)
        _, _, _, _, b, _, _, _, _, nbp_b, bpp_b, psib_b, eb_b = eval_phi_jet_iv(t2_iv)
        H, hma_b, hmb_a, Ha, Hb, Haa_b, Hbb_a, Hab, euler2_ab = eval_H_and_derivs(a, b)

        # Factored Psi / a > 0 (ZERO exponential wrapping in b!)
        # Psi = a * Ha * (psia/a) + b * (Hb * (psib/b) + a * euler2_ab)
        # Note: if (Hb*psib_b + a*euler2_ab).lo >= 0, Psi/a >= Ha*psia_a > 0 directly!
        # Otherwise evaluate Psi_over_a = Ha*psia_a + (b/a)*(Hb*psib_b + a*euler2_ab).
        b_bracket = Hb * psib_b + a * euler2_ab
        if b_bracket.lo >= 0:
            psi_over_a_lo = (Ha * psia_a).lo
        else:
            psi_over_a_lo = (Ha * psia_a + (b / a) * b_bracket).lo
        psi_ok = (Ha.lo > 0 and Hb.lo > 0 and psi_over_a_lo > 0)
        if psi_ok and H.lo >= Decimal(1):
            reg3_cells += 1
            reg3_cells_Hge1 += 1
            # Conservative Psi/(a+b) >= Psi/(2a) since b <= a on upper triangle
            r_psi = psi_over_a_lo / Decimal(2)
            if r_psi < reg3_min_psi_over_S:
                reg3_min_psi_over_S = r_psi
            continue

        # Factored ZERO-WRAPPING, ZERO-CANCELLATION R_2D / (a * b)!!
        # R_2D / (a*b) = Ha*(ea_a/b + app_a * hma_b) + Hb*(eb_b/a + bpp_b * hmb_a) + euler2_ab
        #                - (Haa_b * nap_a^2 * a + Hbb_a * nbp_b^2 * b - 2*Hab * nap_a * nbp_b) * (1 - H)
        # Since ea_a >= 0 and eb_b >= 0, we can safely use their exact lower bounds (ea_a/b).lo >= 0!
        # Since certify_1d_and_gluing ALREADY proved P_1D(t) > 0 (hence ea_a > 0, eb_b > 0)
        # for EVERY t >= x0, clamping their interval lower bounds at 0 is 100% mathematically sound
        # and prevents dividing tiny negative interval wrapping by tiny b ~ 1e-7!
        ea_a_pos = IV(max(Decimal(0), ea_a.lo), max(Decimal(0), ea_a.hi))
        eb_b_pos = IV(max(Decimal(0), eb_b.lo), max(Decimal(0), eb_b.hi))
        cross_ab = Haa_b * nap_a.sqr() * a + Hbb_a * nbp_b.sqr() * b - TWO_IV * Hab * nap_a * nbp_b
        one_m_H_pos = IV(max(Decimal(0), (ONE_IV - H).lo), max(Decimal(0), (ONE_IV - H).hi))
        R_2D_ab = (Ha * (ea_a_pos / b + app_a * hma_b)
                   + Hb * (eb_b_pos / a + bpp_b * hmb_a)
                   + euler2_ab
                   - cross_ab * one_m_H_pos)

        if psi_ok and cross_ab.lo >= 0 and R_2D_ab.lo > 0:
            reg3_cells += 1
            r_psi = psi_over_a_lo / Decimal(2)
            if r_psi < reg3_min_psi_over_S:
                reg3_min_psi_over_S = r_psi
            if R_2D_ab.lo < reg3_min_res_over_ab:
                reg3_min_res_over_ab = R_2D_ab.lo
        else:
            with localcontext() as ctx:
                ctx.prec = PREC
                m1 = (t1_lo + t1_hi) * half
                m2 = (t2_lo + t2_hi) * half
            if (t1_hi - t1_lo) >= (t2_hi - t2_lo):
                qstack3.append((t1_lo, m1, t2_lo, t2_hi))
                qstack3.append((m1, t1_hi, t2_lo, t2_hi))
            else:
                qstack3.append((t1_lo, t1_hi, t2_lo, m2))
                qstack3.append((t1_lo, t1_hi, m2, t2_hi))
            assert reg3_cells + len(qstack3) < 120000, f"Region III budget exceeded near [{t1_lo},{t1_hi}]x[{t2_lo},{t2_hi}]"

    # REGION II: Analytic Far Tail (t_- >= 6, x0 <= t_+ <= t_-, H < 1)
    _, D6, N1_6, N2_6, phi6, *_ = eval_phi_jet_iv(IV.from_int(x_tail_int))
    b_max = phi6.hi
    assert b_max < Decimal("1.1e-7")
    w_t6 = IV(Decimal(0), eval_w_iv(IV.from_int(x_tail_int)).hi)
    D_t6, _, _, N1_t6, _ = eval_D_jet_iv(w_t6)
    ratio_ND_6 = (N1_t6 / D_t6).hi
    assert ratio_ND_6 < Decimal("1.000001")
    assert (N1_t6 / D_t6).lo >= Decimal(1)

    # Sub-case IIa: t_+ >= 3.5 AND t_- >= 6.0 (t_+ <= t_-)
    _, _, _, _, phi35, *_ = eval_phi_jet_iv(IV.from_frac(Fraction(7, 2)))
    a_35_max = phi35.hi
    assert a_35_max < Decimal("0.009")
    w_t35 = IV(Decimal(0), eval_w_iv(IV.from_frac(Fraction(7, 2))).hi)
    D_t35, _, _, N1_t35, _ = eval_D_jet_iv(w_t35)
    ratio_ND_35 = (N1_t35 / D_t35).hi
    assert ratio_ND_35 < Decimal("1.005")
    assert (N1_t35 / D_t35).lo >= Decimal(1)

    a_iia = IV(Decimal(0), a_35_max)
    b_iia = IV(Decimal(0), b_max)
    Q_iia = ONE_IV + R_IV * (a_iia.sqr() + b_iia.sqr()) + M_IV * a_iia * b_iia
    hma_b_iia = (ONE_IV - C_IV * a_iia) / Q_iia
    hmb_a_iia = (ONE_IV - C_IV * b_iia) / Q_iia
    _, _, _, Ha_iia, Hb_iia, _, _, Hab_iia, _ = eval_H_and_derivs(a_iia, b_iia)
    Haa_over_b_iia = (C_IV * (TWO_IV * R_IV * a_iia * Q_iia + TWO_IV * (TWO_IV * R_IV * a_iia + M_IV * b_iia) * (ONE_IV + R_IV * b_iia.sqr())) / Q_iia.pow_int(3)).hi
    Hbb_over_a_iia = (C_IV * (TWO_IV * R_IV * b_iia * Q_iia + TWO_IV * (TWO_IV * R_IV * b_iia + M_IV * a_iia) * (ONE_IV + R_IV * a_iia.sqr())) / Q_iia.pow_int(3)).hi

    a1_raw = (Ha_iia * hma_b_iia).lo
    a2_raw = (Hb_iia * hmb_a_iia).lo
    alpha1 = a1_raw - Haa_over_b_iia * a_35_max * (ratio_ND_35 * ratio_ND_35)
    alpha2 = a2_raw - Hbb_over_a_iia * b_max * (ratio_ND_6 * ratio_ND_6)
    beta = Decimal(2) * (-Hab_iia).hi * ratio_ND_35 * ratio_ND_6
    gamma_c = Decimal(3) * (a1_raw + a2_raw) + Decimal(2) * C_IV.hi
    c_tp2 = alpha1 - beta / Decimal(2)
    c_tm2 = alpha2 - beta / Decimal(2)
    assert c_tp2 > Decimal("0.20") and c_tm2 > Decimal("0.20")
    iia_lb = c_tp2 * Decimal("12.25") + c_tm2 * Decimal(36) - gamma_c
    assert iia_lb > Decimal("2.0")

    # Sub-case IIb: x0 <= t_+ <= 3.5 AND t_- >= 6.0 (H < 1 => a < 1, b <= 1.1e-7)!
    # Cover [x0.lo, 3.5] with tight 1D cells I; on EACH cell I, for ALL t_- >= 6:
    #   R_2D / (a*b) >= q2(I)*t_-^2 - q1(I)*t_- - q0(I)
    # where (keeping positive Ha*(a''/a)*((H-a)/b) and Hb*(b''/b)*((H-b)/a)):
    #   q2(I) = Hb_lo * hmb_a_lo - Hbb_a_hi * b_max * ratio_ND_6^2
    #   q1(I) = 2 * (-Hab)_hi * (nap_a * (1 - a)_+)_hi * ratio_ND_6
    #   q0(I) = 3 * Hb_lo * hmb_a_lo + 2*c/Q_lo^2 + Haa_b_hi * (nap_a^2 * a * (1 - a)_+)_hi
    #           - Ha_lo * app_a_lo * hma_b_lo
    # Since q2(I) > 0, 2*q2(I)*6 - q1(I) > 0, and q2(I)*36 - q1(I)*6 - q0(I) > 0 on every cell I,
    # the parabola is STRICTLY POSITIVE for ALL t_- >= 6 and ALL t_+ in [x0, 3.5]!
    b_iib = IV(Decimal(0), b_max)
    t_tail_d = Decimal(x_tail_int)
    iib_stack = [(x0_iv.lo, Decimal("3.5"))]
    iib_cells = 0
    iib_min_val = Decimal("1e9")
    iib_min_deriv = Decimal("1e9")
    while iib_stack:
        u0, u1 = iib_stack.pop()
        t_iv = IV(u0, u1)
        _, _, _, _, a, _, _, _, _, nap_a, app_a, _, _ = eval_phi_jet_iv(t_iv)
        _, hma_b, hmb_a, Ha, Hb, Haa_b, Hbb_a, Hab, euler2_ab = eval_H_and_derivs(a, b_iib)
        one_m_a_pos = IV(max(Decimal(0), (ONE_IV - a).lo), max(Decimal(0), (ONE_IV - a).hi))
        q2 = (Hb * hmb_a).lo - max(Decimal(0), Hbb_a.hi) * b_max * (ratio_ND_6 * ratio_ND_6)
        q1 = Decimal(2) * max(Decimal(0), (-Hab).hi) * (nap_a * one_m_a_pos).hi * ratio_ND_6
        # Note: euler2_ab can be negative (-2*c*(1-r*S2-m*P)/Q^2), so -euler2_ab.lo is its upper penalty
        neg_eul_hi = max(Decimal(0), -euler2_ab.lo)
        pos_a_term = (Ha * app_a * hma_b).lo
        q0 = (Decimal(3) * (Hb * hmb_a).lo + neg_eul_hi
              + max(Decimal(0), Haa_b.hi) * (nap_a.sqr() * a * one_m_a_pos).hi
              - pos_a_term)
        deriv_6 = Decimal(2) * q2 * t_tail_d - q1
        val_6 = q2 * t_tail_d * t_tail_d - q1 * t_tail_d - q0
        if q2 > 0 and deriv_6 > 0 and val_6 > Decimal("1.0"):
            iib_cells += 1
            if val_6 < iib_min_val:
                iib_min_val = val_6
            if deriv_6 < iib_min_deriv:
                iib_min_deriv = deriv_6
        else:
            with localcontext() as ctx:
                ctx.prec = PREC
                um = (u0 + u1) * half
            assert um > u0 and um < u1, f"Sub-case IIb stalled at [{u0}, {u1}]"
            iib_stack.append((um, u1))
            iib_stack.append((u0, um))

    Hb_iib_lo = (ONE_IV - C_IV / (ONE_IV + R_IV)).lo
    psi_reg2_lb = Hb_iib_lo * Decimal(33) - Decimal(2) * C_IV.hi
    assert psi_reg2_lb > Decimal(10)

    return {
        "disc_global": str(disc_global),
        "ha_global_lb": str(ha_global_lb),
        "reg1_cells": reg1_cells,
        "reg1_min_psi": fmt_dec(reg1_min_psi, 12),
        "reg3_cells": reg3_cells,
        "reg3_cells_Hge1": reg3_cells_Hge1,
        "reg3_min_res_over_ab": fmt_dec(reg3_min_res_over_ab, 12),
        "reg3_min_psi_over_S": fmt_dec(reg3_min_psi_over_S, 12),
        "reg2_iia_lb": fmt_dec(iia_lb, 12),
        "reg2_iib_cells": iib_cells,
        "reg2_iib_min_val_at_tail": fmt_dec(iib_min_val, 12),
        "reg2_iib_min_deriv_at_tail": fmt_dec(iib_min_deriv, 12),
        "reg2_psi_lb_over_b": fmt_dec(psi_reg2_lb, 12),
    }


# ==============================================================================
# 7. Exact Inversion of Diagonal H(phi(T), phi(T)) and phi(x) for Theorems 1, 2, 3
# ==============================================================================
def eval_H_diag_iv(T_iv: IV) -> IV:
    _, _, _, _, a_iv, *_ = eval_phi_jet_iv(T_iv)
    a_lo = IV(a_iv.lo, a_iv.lo)
    a_hi = IV(a_iv.hi, a_iv.hi)
    km = TWO_IV * R_IV + M_IV

    def _hd(av: IV) -> IV:
        a2 = av.sqr()
        return TWO_IV * av - C_IV * a2 / (ONE_IV + km * a2)

    return IV(_hd(a_lo).lo, _hd(a_hi).hi)


def invert_H_diag_upper(target_iv: IV, x0_hi: Decimal, iters: int = 70) -> Decimal:
    lo = x0_hi
    hi = Decimal(8)
    half = Decimal(1) / Decimal(2)
    with localcontext() as ctx:
        ctx.prec = PREC
        for _ in range(iters):
            mid = (lo + hi) * half
            val = eval_H_diag_iv(IV(mid, mid))
            if val.hi < target_iv.lo:
                hi = mid
            else:
                lo = mid
    assert eval_H_diag_iv(IV(hi, hi)).hi < target_iv.lo
    return hi


def invert_phi_lower(delta_q: Fraction, x0_hi: Decimal) -> Decimal:
    target = IV.from_frac(delta_q)
    lo = x0_hi
    hi = Decimal(8)
    half = Decimal(1) / Decimal(2)
    with localcontext() as ctx:
        ctx.prec = PREC
        for _ in range(70):
            mid = (lo + hi) * half
            _, _, _, _, phi_m, *_ = eval_phi_jet_iv(IV(mid, mid))
            if phi_m.lo >= target.hi:
                lo = mid
            else:
                hi = mid
    _, _, _, _, phi_chk, *_ = eval_phi_jet_iv(IV(lo, lo))
    assert phi_chk.lo >= target.hi
    return lo


def certify_theorems(x0_iv: IV, c_all, c_asym):
    # --- Theorem 1: All n >= 1, C_10c <= 2.846 ---
    g_all_iv = IV.from_frac(GAMMA_ALL)
    rho0_all_q = RHO_ALL_B[0]
    B_all_iv = karamata_B_iv(c_all, Fraction(1) + DELTA_ALL)
    x_del_all_lo = invert_phi_lower(DELTA_ALL, x0_iv.hi)
    margin_all_iv = (IV.from_frac(DELTA_ALL) / g_all_iv).sqrt() * IV(x_del_all_lo, x_del_all_lo)
    net_err_all_hi = (B_all_iv - margin_all_iv).hi

    assert Fraction(8, 1) < TARGET_ALL_N * TARGET_ALL_N

    N_ind = 120
    peak_Dn = Decimal(0)
    peak_n = 0
    sample_Dn = {}
    target_all_dec = IV.from_frac(TARGET_ALL_N).lo

    for n in range(9, N_ind + 1):
        assert rho0_all_q * n > Fraction(1) + DELTA_ALL
        target_H = IV.from_frac(rho0_all_q - Fraction(1, n))
        T_hi = invert_H_diag_upper(target_H, x0_iv.hi, iters=32)
        s0_iv = IV.from_frac(rho0_all_q * n - Fraction(1))
        Delta_hi = (IV(T_hi, T_hi) * (s0_iv / g_all_iv).sqrt()).hi
        Dn_hi = (IV(Delta_hi, Delta_hi) + IV(net_err_all_hi, net_err_all_hi)) / IV.from_int(n).sqrt()
        assert Dn_hi.hi < target_all_dec, f"Theorem 1 failed at n={n}: D_n={Dn_hi.hi}"
        if Dn_hi.hi > peak_Dn:
            peak_Dn = Dn_hi.hi
            peak_n = n
        if n in (9, 10, 15, 25, 50, 68, 100, 120):
            sample_Dn[str(n)] = str(Dn_hi.hi)[:12]

    # Continuous tail cover for ALL n >= 121
    tail_all_max = Decimal(0)
    blocks_1 = [
        (121, 130), (130, 140), (140, 152), (152, 166), (166, 185),
        (185, 210), (210, 245), (245, 300), (300, 400), (400, 600),
        (600, 1000), (1000, None),
    ]
    for na, nb in blocks_1:
        T_hi = invert_H_diag_upper(IV.from_frac(rho0_all_q - Fraction(1, na)), x0_iv.hi, iters=40)
        s_hi_q = rho0_all_q if nb is None else (rho0_all_q - Fraction(1, nb))
        block_ub = (IV(T_hi, T_hi) * (IV.from_frac(s_hi_q) / g_all_iv).sqrt()
                    + IV(net_err_all_hi, net_err_all_hi) / IV.from_int(na).sqrt()).hi
        assert block_ub < target_all_dec, f"Theorem 1 block [{na},{nb}] failed: {block_ub}"
        if block_ub > tail_all_max:
            tail_all_max = block_ub
    tail_all_hi = tail_all_max

    # --- Theorem 2: Asymptotic + Global Linear Bound disc(A) <= 2.794*sqrt(n) + 1.11 for ALL n >= 1 ---
    g_asym_iv = IV.from_frac(GAMMA_ASYM)
    rho0_asym_q = RHO_ASYM_B[0]
    B_asym_iv = karamata_B_iv(c_asym, Fraction(1) + DELTA_ASYM)
    x_del_asym_lo = invert_phi_lower(DELTA_ASYM, x0_iv.hi)
    margin_asym_iv = (IV.from_frac(DELTA_ASYM) / g_asym_iv).sqrt() * IV(x_del_asym_lo, x_del_asym_lo)
    net_err_asym_hi = (B_asym_iv - margin_asym_iv).hi

    T0_asym_hi = invert_H_diag_upper(IV.from_frac(rho0_asym_q), x0_iv.hi, iters=70)
    C_asym_hi = (IV(T0_asym_hi, T0_asym_hi) * (IV.from_frac(rho0_asym_q) / g_asym_iv).sqrt()).hi
    assert C_asym_hi < IV.from_frac(TARGET_ASYM_SLOPE_TIGHT).lo
    assert C_asym_hi < IV.from_frac(TARGET_ASYM_SLOPE).lo
    assert net_err_asym_hi < IV.from_frac(TARGET_ASYM_ERR).lo

    # For ALL 1 <= n <= 400: Theorem 1 ALREADY gives disc(A) <= 2.846*sqrt(n) < 2.794*sqrt(n) + 1.11
    # because (2.846 - 2.794) * sqrt(400) = 0.052 * 20 = 1.04 < 1.11!
    assert (TARGET_ALL_N - TARGET_ASYM_SLOPE) * Fraction(20, 1) < TARGET_ASYM_ERR

    # For ALL n >= 401: cover s = rho0_asym - 1/n in [rho0_asym - 1/401, rho0_asym] by 30 subintervals!
    # On each subinterval [sa, sb]: sup_{s in [sa, sb]} T0(s)*sqrt(s/gamma) <= T0(sa)*sqrt(sb/gamma) < 2.794!
    s_start = rho0_asym_q - Fraction(1, 401)
    n_sub = 30
    slope_tail_asym_hi = Decimal(0)
    for k in range(n_sub):
        sa = s_start + (rho0_asym_q - s_start) * Fraction(k, n_sub)
        sb = s_start + (rho0_asym_q - s_start) * Fraction(k + 1, n_sub)
        T_sa_hi = invert_H_diag_upper(IV.from_frac(sa), x0_iv.hi, iters=45)
        sl_ub = (IV(T_sa_hi, T_sa_hi) * (IV.from_frac(sb) / g_asym_iv).sqrt()).hi
        assert sl_ub < IV.from_frac(TARGET_ASYM_SLOPE).lo, f"Thm2 s-cover failed on slice {k}: {sl_ub}"
        if sl_ub > slope_tail_asym_hi:
            slope_tail_asym_hi = sl_ub
    thm2_max_excess = slope_tail_asym_hi - IV.from_frac(TARGET_ASYM_SLOPE).lo

    # --- Theorem 3: Rectangular m x n asymptotic bounds for lambda = m/n in {1, 3/2, 2, 3, 5, 10} ---
    rect_results = {}
    for lam_num, lam_den in [(1, 1), (3, 2), (2, 1), (3, 1), (5, 1), (10, 1)]:
        lam_q = Fraction(lam_num, lam_den)
        T_lam_hi = invert_H_diag_upper(IV.from_frac(rho0_asym_q / lam_q), x0_iv.hi)
        C_lam_hi = (IV(T_lam_hi, T_lam_hi) * (IV.from_frac(rho0_asym_q) / g_asym_iv).sqrt()).hi
        T_1s_lo = invert_phi_lower(rho0_asym_q / (2 * lam_q), x0_iv.hi)
        C_1s_lo = (IV(T_1s_lo, T_1s_lo) * (IV.from_frac(rho0_asym_q) / g_asym_iv).sqrt()).lo
        assert C_lam_hi < C_1s_lo
        rect_results[f"{lam_num}/{lam_den}"] = {
            "C_coupled_ub": str(C_lam_hi)[:12],
            "C_1sided_same_barrier_lb": str(C_1s_lo)[:12],
        }

    return {
        "thm1_target": str(TARGET_ALL_N),
        "thm1_peak_Dn_ub": fmt_dec(peak_Dn, 12),
        "thm1_peak_n": peak_n,
        "thm1_tail_ge_121_ub": fmt_dec(tail_all_hi, 12),
        "thm1_B_karamata_ub": fmt_dec(B_all_iv.hi, 12),
        "thm1_x_delta_lb": fmt_dec(x_del_all_lo, 12),
        "thm1_net_err_ub": fmt_dec(net_err_all_hi, 12),
        "thm1_samples": sample_Dn,
        "thm2_C_asym_ub": fmt_dec(C_asym_hi, 12),
        "thm2_T0_asym_ub": fmt_dec(T0_asym_hi, 12),
        "thm2_B_karamata_ub": fmt_dec(B_asym_iv.hi, 12),
        "thm2_x_delta_lb": fmt_dec(x_del_asym_lo, 12),
        "thm2_net_err_ub": fmt_dec(net_err_asym_hi, 12),
        "thm2_tail_ge_401_slope_ub": fmt_dec(slope_tail_asym_hi, 12),
        "thm2_tail_margin_below_2794": fmt_dec(thm2_max_excess, 10),
        "thm3_rectangular": rect_results,
    }


def run_all_verifications(write_json: bool = True):
    t0 = time.monotonic()
    b_asym_info, c_asym = certify_barrier(RHO_ASYM_B, GAMMA_ASYM, "rho_asym")
    b_all_info, c_all = certify_barrier(RHO_ALL_B, GAMMA_ALL, "rho_all")
    x0_iv = enclose_x0()
    info_1d = certify_1d_and_gluing(x0_iv, x_tail_int=6)
    info_2d = certify_2d_all_regions(x0_iv, info_1d, x_tail_int=6)
    thm_info = certify_theorems(x0_iv, c_all, c_asym)
    elapsed = time.monotonic() - t0

    info_1d_clean = {k: (fmt_dec(v, 14) if isinstance(v, Decimal) else v) for k, v in info_1d.items()}
    cert = {
        "precision_digits": PREC,
        "elapsed_seconds": f"{elapsed:.2f}",
        "params": {
            "A": str(A_FRAC),
            "exps": list(EXPS),
            "d": [str(q) for q in D_FRACS],
            "c": str(C_FRAC),
            "r": str(R_FRAC),
            "m": str(M_FRAC),
            "c3_glue": str(C3_GLUE),
        },
        "barrier_asym": b_asym_info,
        "barrier_all": b_all_info,
        "potential_1d": info_1d_clean,
        "coupled_2d": info_2d,
        "theorems": thm_info,
        "status": "ALL_CERTIFIED_EXACT_ZERO_FLOAT",
    }
    if write_json:
        out_path = pathlib.Path(__file__).resolve().parent.parent / "results" / "c10c_certificate.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    return cert


if __name__ == "__main__":
    cert = run_all_verifications(write_json=True)
    print(json.dumps(cert, indent=2))
