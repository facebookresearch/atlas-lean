# Second-order sufficient condition for sparse tumour control

**Second-order sufficient condition for sparse tumour control** (Sprekels and Tröltzsch,
Theorem 3.6). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`) with
`uLow i < 0 < uHigh i` for `i = 0, 1`, and the cost data `c` satisfy (C1)–(C2)
(`CostData.Assumptions`). Let `u` be an admissible control (`IsAdmissible`) with strong solution
`(μ, φ, σ)` (`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let
`lam` satisfy the first-order system `SatisfiesFirstOrder S c u p r lam`. Assume the coercivity
condition: for every critical direction `v` (`IsCriticalDirection`) that is not zero almost
everywhere on `Q` and every linearized solution `(η, ξ, θ)` in the direction `v`
(`IsLinearizedSolution`), `secondVariation S c μ φ σ p q r v η ξ θ > 0`. Then there are
`ε > 0` and `τ > 0` such that `cost S c u φ + τ ‖w - u‖²_{L²(Q)²} ≤ cost S c w φ'` for every
admissible `w` with `‖w - u‖²_{L²(Q)²} < ε²` (`controlNormSq`) and every strong solution
`(μ', φ', σ')` for `w`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 3.3, Theorem 3.6, the coercivity condition (3.42) and the growth condition (3.43).
