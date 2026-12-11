# Optimality system of the penalized tumor-control problem

Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and let the growth rate `d` be
continuously differentiable, as the derivative `d'` in equation (10) requires. Let `ε > 0` and let
`(y, g, u)` solve the penalized Problem (P_ε) (`Problem.IsPenaltyOptimal`), with concentration
`s = drugConcentration M₀ u`. Then there is an adjoint state `(p₁, h₁, p₂)`
(`Problem.IsAdjointState`) solving the dual system
`-p₁' + A p₁ - d(s) p₁ = -y`, `p₁(T) = 0`, and
`-p₂' + M₀ p₂ + ε⁻¹ f₁'(s) + ε⁻¹ χ(s, t) = d'(s) (y, p₁)`, `p₂(T) = 0`,
where `A = -∇ · (k ∇ ·)` with Dirichlet conditions, `f₁'(s) = 2 (s - s₊)₊`,
`χ(s, t) = -2 (s₋ - s)₊` for `t ≥ t₀` and `0` for `t < t₀`, and `(y, p₁)(t) = ∫_Ω y p₁ dx`; the
optimal supply is `u = λ⁻¹ p₂` almost everywhere on `(0, T)`; and the adjoint state is unique:
every adjoint state agrees with `(p₁, h₁)` almost everywhere on `Q` and with `p₂` on `[0, T]`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equations (9) and (10), https://doi.org/10.48550/arXiv.2407.08345.
