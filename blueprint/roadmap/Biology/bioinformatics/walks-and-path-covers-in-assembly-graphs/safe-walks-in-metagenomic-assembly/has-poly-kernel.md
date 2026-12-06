# Polynomial kernels

A parameterized problem `P` has a polynomial kernel when there are a
polynomial `q` with natural-number coefficients and a polynomial-time computable map `K` from pairs
of bitstrings to pairs of a bitstring and a natural number such that, for every bitstring `x` and
every `k ∈ ℕ`, the pair `(x', k') = K(x, 1ᵏ)` satisfies `|x'| ≤ q(k)`, `k' ≤ q(k)` and
`P(x, k) = P(x', k')`. Here `1ᵏ` is the list of `k` entries `true`, so `K` reads the parameter in
unary.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 2, "Parameterized complexity".
