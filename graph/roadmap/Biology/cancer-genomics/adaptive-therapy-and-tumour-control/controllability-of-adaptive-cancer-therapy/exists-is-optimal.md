# Existence of a drug-window-constrained optimal control

Let the problem `P` satisfy
(i)–(ii) with `λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`), and the window compatibility
condition (6), `(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊` (`Problem.WindowCompatible`). Then
Problem (P) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` whose concentration
satisfies `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`, minimizing
`J(y, u) = ½ ∫_Q y² + (λ / 2) ∫_{(0, T)} u²` among all such triples (`Problem.IsOptimal`).

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 1, https://doi.org/10.48550/arXiv.2407.08345.
