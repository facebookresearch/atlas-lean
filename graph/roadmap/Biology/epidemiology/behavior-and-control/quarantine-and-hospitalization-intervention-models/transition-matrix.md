# Transition matrix of the linearized infection step

For infection rates `B`, healing
rates `D` and an initial state `(x₀, r₀)`, `transitionMatrix B D x₀ r₀` is
`1 - diagonal D + diagonal (fun i ↦ 1 - x₀ i - r₀ i) * B`, the matrix `M₋ₚ` when `B = B₋ₚ`.

## Sources

- Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 5, definition of `M₋ₚ` before Theorem 5.1.
