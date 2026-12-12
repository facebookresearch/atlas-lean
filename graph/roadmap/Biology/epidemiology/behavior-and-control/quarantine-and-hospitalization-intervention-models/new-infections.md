# Number of new infections

With `m i t = x i(t) + r i(t)` along
`trajectory B D x₀ r₀`, `newInfections B D x₀ r₀ = ∑ i, |(⨆ t, m i t) - (x₀ i + r₀ i)|`, the
`ℓ¹` norm of `m* - m(0)`. Here `⨆` is the real supremum, which Mathlib sets to `0` for a set
with no upper bound.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 3 (definition of `m` and `m*`) and Section 4, Problem 1, equation (7) (`σ(P) = ‖m* - m(0)‖₁`).
