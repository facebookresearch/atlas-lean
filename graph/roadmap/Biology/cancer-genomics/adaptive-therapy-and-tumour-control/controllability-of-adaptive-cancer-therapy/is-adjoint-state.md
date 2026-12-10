# Adjoint state of Problem (P_ε)

For a penalty parameter `ε`, a density `y` and a supply `u`
with concentration `s = drugConcentration M₀ u`, a triple `(p₁, h₁, p₂)` solves the dual system
(9)–(10) when `(p₁, h₁)` is a weak solution (`IsBackwardWeakSolution`) of
`-p₁' + A p₁ - d(s) p₁ = -y`, `p₁(T) = 0`, and `p₂` solves
`-p₂' + M₀ p₂ + ε⁻¹ f₁'(s) + ε⁻¹ χ(s, t) = d'(s) (y, p₁)`, `p₂(T) = 0`, in integral form:
the right-hand side `Problem.adjointRhs` is integrable on `[0, T]` and
`p₂(t) = ∫_t^T (d'(s) (y, p₁) - M₀ p₂ - ε⁻¹ (f₁'(s) + χ(s, τ))) dτ` for every `t ∈ [0, T]`. Here
`f₁'(s) = 2 (s - s₊)₊`, `χ(s, t) = -2 (s₋ - s)₊` for `t ≥ t₀` and `0` for `t < t₀`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equations (9) and (10), https://doi.org/10.48550/arXiv.2407.08345.
