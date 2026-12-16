# The sensitivity as an explicit convolution

For `N`, `A`, `pCell`, `pAmb` and a level `f`,
with `n₁ = N - ambientReads N A`, `n₂ = ambientReads N A` and `T = infectionThreshold N pAmb f`,
`sensitivity N A pCell pAmb f = ∑_{i ≤ n₁} ∑_{j ≤ n₂} [T < i + j] b(n₁, pCell, i) b(n₂, pAmb, j)`
with `b(n, p, i) = C(n, i) pⁱ (1 − p)^(n − i)`. The source's display of this convolution carries
the summation bounds of the distribution function; this tail formula is derived.

## Sources

- D. J. Kotliar, A. E. Lin, J. Logue et al., Cell 183 (2020) 1383–1401, STAR Methods, "Estimation of the infection receiver operator characteristic", https://doi.org/10.1016/j.cell.2020.10.002.
