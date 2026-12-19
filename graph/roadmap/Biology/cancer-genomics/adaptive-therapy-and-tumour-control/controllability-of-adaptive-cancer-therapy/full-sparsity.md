# Full sparsity of locally optimal tumour controls

**Full sparsity of locally optimal tumour controls** (Sprekels and Tröltzsch, Theorem 3.4).
Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`) with
`uLow i < 0 < uHigh i` for `i = 0, 1`, and the cost data `c` satisfy (C1)–(C2)
(`CostData.Assumptions`). Let `u` be an admissible control (`IsAdmissible`) with strong solution
`(μ, φ, σ)` (`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let
`u` be locally optimal in `L^∞(Q)²` (`IsLocalMinimizer`). Then there is `lam` with
`SatisfiesFirstOrder S c u p r lam` such that, almost everywhere on `Q`, the projection formulas
`u₁ = max u̲₁ (min ū₁ (-(-h p + κ lam₁) / b₃))` and `u₂ = max u̲₂ (min ū₂ (-(r + κ lam₂) / b₃))`
hold, and `u₁ = 0 ↔ |h p| ≤ κ` and `u₂ = 0 ↔ |r| ≤ κ` almost everywhere on `Q`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.2, Theorem 3.4, (3.21)–(3.22) and (3.26)–(3.29).
