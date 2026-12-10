# k-Flow Decomposition is fixed-parameter tractable

For the k-Flow Decomposition problem
`kfdParam`, parameterized by the number `k` of paths, there are a computable function
`f : ℕ → ℕ` and a polynomial-time computable function `A` from pairs of bitstrings to booleans such
that `kfdParam x k = A (x, 1^{f(k)})` for every bitstring `x` and every `k ∈ ℕ`, where `1^{f(k)}`
is the list of `f(k)` entries `true`. This is the padded-input form of fixed-parameter
tractability of `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPT`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Theorem 1 (an algorithm running in time `2^{O(k²)} (n + λ)`) and Theorem 7.
