# Breaking the One-Sided Barrier on Spencer's Discrepancy Constant ($C_{10c} \le 2.846$)

**Rank-1 Coupled Symmetric Row Potentials, Exact Dawson Coordinate Barrier Ceiling, Zero-Float 50-Digit Outward-Rounded Certification, and Standalone Lean 4.36.0 Formalization**

*Lluís Eriksson — Independent Researcher, Östersund, Sweden*

---

## Headline Results (`teorth/optimizationproblems` Problem `10c`)

Let $D_n := \sup_{A \in [-1,1]^{n \times n}} \operatorname{disc}(A)/\sqrt{n}$, where $\operatorname{disc}(A) := \min_{x \in \{\pm 1\}^n} \|Ax\|_\infty$, and $C_{10c} := \sup_{n \ge 1} D_n$.

| Theorem | Certified Bound | Prior Record & Margin |
| :--- | :--- | :--- |
| **Theorem 1 (All $n \ge 1$)** | $C_{10c} \le \mathbf{1423/500 = 2.846}$ (peak $2.845523$ at $n=69$; tail $n \ge 121 \le 2.845797$) | Beats Iqbal (Dec 2026: `2.899`) by `0.053` and Reis–Song (Sep 2026: `3.999112`) by `1.153` |
| **Theorem 2 (Asymptotic & Global Linear)** | $\limsup_{n\to\infty} D_n \le \mathbf{2.7936}$ (certified `2.793533`); globally $\operatorname{disc}(A) \le \mathbf{2.794}\sqrt{n} + \mathbf{1.11}$ for all $n \ge 1$ | Shatters Iqbal (`2.8297`) by `0.036` and breaks the fundamental 1-sided ODE barrier (`2.822924`) by `0.0294` |
| **Theorem 3 (Rectangular $m \times n$)** | Strictly beats 1-sided potential for all aspect ratios $\lambda = m/n \in \{1, 3/2, 2, 3, 5, 10\}$ (`2.7935`, `3.0280`, `3.1815`, `3.3833`, `3.6182`, `3.9102`) | Coupling gain $\Delta C(\lambda) = \Theta(\lambda^{-1}/\sqrt{\ln\lambda})$ |
| **Theorem 4 (Exact Barrier Ceiling & PDE Floor)** | Exact coordinate barrier ceiling $\gamma_{\max}(\rho_0) = F(\sqrt{-\ln(1-\rho_0)})^2$ (Dawson's integral), global max $\gamma^* = F_{\max}^2 \approx 0.292729$ at $\rho_0^* \approx 0.574285$; continuum $1{+}1$D PDE floor $C_{\mathrm{PDE}} \approx 2.7782$ | Closed-form analytic proof + numerical benchmark |

## Key Mathematical Ideas

1. **Rank-1 Collinearity Collapse ($2n \to n$):** Because $\langle -a_i, v \rangle^2 = \langle a_i, v \rangle^2$, each matrix row $a_i$ consumes only **one** rank-1 slot in the Matrix Capped Trace Lemma, reducing $2n$ one-sided additive potentials to $n$ symmetric coupled potentials $H(\phi(t_{i+}), \phi(t_{i-}))$.
2. **Signed-Weight Capped Trace Lemma:** Replacing Hessian weights $w_i$ by $w_i^+ = \max(w_i, 0)$ discharges rows automatically whenever $H \ge 1$ from $\Psi > 0$ alone, requiring zero convexity condition on $H_{uu}$ inside $H \ge 1$.
3. **Quadratic-Denominator Rational Coupling:**
   $$H(a,b) = a + b - \frac{(37/50)\,ab}{1 + (4/25)(a^2+b^2) + (3/4)\,ab}$$
   with rational square $r = (2/5)^2$, $4r - c^2 = 231/2500 > 0$, global uniform monotonicity $H_a, H_b \ge 3/40 > 0$, strict max dominance $H(a,b) > \max(a,b)$, and exact Euler identity $E_2(a,b) \ge 0$ for all $a \ge 5/2$ or $a,b \ge 1$.

## Two-Layer Verification Architecture

### Layer 1 — Standalone `Init`-Only Lean 4.36.0 (`lean/`)
- `lean/C10cCoupledSpencer.lean` (1,836 lines, **zero Mathlib**, **zero `sorryAx`**, **zero `native_decide`**)
- `lean/AuditAxioms.lean` audits all **28 major theorems** (`propext`, `Classical.choice`, `Quot.sound` only).

```bash
cd lean
lean -DwarningAsError=true -o C10cCoupledSpencer.olean C10cCoupledSpencer.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

### Layer 2 — Dual Independent Directed-Rounding Interval Verifiers (`src/` & `tests/`)
- `src/verify_c10c_coupled.py` uses **exclusively the Python standard library** (`decimal`, `fractions`, `math`, `json`), AST-verified to contain zero float literals and zero `float()` calls, in 50-digit outward-rounded arithmetic.
- `src/replicate_mpmath_iv.py` is a **completely independent second-tool replicator** built on `mpmath.iv` (40-digit directed-rounding interval arithmetic, zero shared code and zero dependency on Python's `decimal` module) that independently re-certifies the 1D cover, Regions I–III, and Theorems 1–3 (`results/c10c_mpmath_replication.json`).
- `tests/test_c10c_coupled.py` runs 14 adversarial checks (AST purity audit, 8 negative controls, Karamata stress test, and full certificate verification).

```bash
pytest -v -W error tests/test_c10c_coupled.py
python3 src/verify_c10c_coupled.py
python3 src/replicate_mpmath_iv.py
```

## Repository Structure

```text
├── lean/
│   ├── C10cCoupledSpencer.lean      # Standalone Init-only Lean 4.36.0 proof (28 theorems)
│   └── AuditAxioms.lean             # Kernel axiom audit script
├── src/
│   ├── verify_c10c_coupled.py       # Zero-float 50-digit outward-rounded stdlib verifier
│   └── generate_figures.py          # 300-DPI publication figure generator
├── tests/
│   └── test_c10c_coupled.py         # 14 adversarial & AST-purity pytest controls
├── results/
│   └── c10c_certificate.json        # Machine-generated exact certificate
├── figures/                         # 300-DPI PNG figures
├── paper/
│   ├── spencer_c10c_coupled_pde.tex # Canonical LaTeX manuscript (zero warnings)
│   └── spencer_c10c_coupled_pde.pdf # Compiled A4 PDF
└── .github/workflows/ci.yml         # Automated pytest + Lean 4.36.0 CI
```

## License

MIT License — see [LICENSE](LICENSE).
