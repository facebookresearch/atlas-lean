# Positive eigenvectors of the block products of a block anti-diagonal matrix

Let `m` and
`n` be finite index sets, `L` an `m × n` and `M` an `n × m` real matrix such that
`[[0, L], [M, 0]]` on `m ⊕ n` is irreducible (Mathlib's `Matrix.IsIrreducible`: nonnegative
entries and, for all indices `i, j`, `i = j` included, a path of positive length from `i` to `j`
along positive entries). Let `ρ` be the spectral radius of `[[0, L], [M, 0]]`, the largest modulus
of a complex eigenvalue (`0` for an empty matrix), a finite nonnegative real number. Then there are
vectors `x, y : m → ℝ` with all entries positive such that `(L M) x = ρ² x` and
`yᵀ (L M) = ρ² yᵀ`, and likewise vectors indexed by `n` for `M L`.

## Sources

- A. Iggidr, G. Sallet and M. O. Souza, arXiv:1409.1470 (2014), Proposition 2.1, last claim, for square `L` and `M` with nonnegative entries; the rectangular case is not stated there.
