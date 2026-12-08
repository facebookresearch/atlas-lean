# The Perron root is the spectral radius

Let `W` be a real square matrix on a nonempty
finite index type with nonnegative entries that is irreducible: for all indices `i`, `j` there is
a path `i = i₀, i₁, …, i_k = j` of length `k ≥ 1` with `W_{i_{t-1} i_t} > 0` for every `t`. Let
`u` have positive entries with `uᵀ W = r uᵀ`. Then `r` is a complex eigenvalue of `W` (a point of
the spectrum of its complexification), and every complex eigenvalue `μ` of `W` has `‖μ‖ ≤ r`.

## Sources

- derived here from `Matrix.IsIrreducible.perron_frobenius`.
