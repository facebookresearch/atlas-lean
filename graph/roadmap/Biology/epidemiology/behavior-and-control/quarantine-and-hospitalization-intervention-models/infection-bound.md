# Infection bound

With `M = transitionMatrix B D x₀ r₀`,
`infectionBound B D x₀ r₀ = ∑ i, (((M + diagonal D - 1) * (1 - M)⁻¹) *ᵥ x₀) i`, that is
`𝟙ᵀ (M + D - I) (I - M)⁻¹ x(0)`; `⁻¹` is Mathlib's matrix inverse, which is `0` for a singular
matrix.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, Theorem 5.1, equation (9).
