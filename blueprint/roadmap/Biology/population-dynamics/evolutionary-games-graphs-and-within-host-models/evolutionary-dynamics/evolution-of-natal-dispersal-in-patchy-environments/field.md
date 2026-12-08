# Natal dispersal model: right-hand side

For a finite set of patches `ι`, a real matrix
`d : Matrix ι ι ℝ`, real functions `s f m : ι → ℝ → ℝ` and a real vector `u : ι → ℝ`,
`field d s f m u : ι → ℝ` is the vector with entries
`field d s f m u i = s i (u i) * ∑ j, d i j * f j (u j) * u j - m i (u i) * u i`.

The source's version: Cantrell, Cosner, Lou and Schreiber write this right-hand side for `n`
patches and `u ∈ S^n`, with `S = [0, ∞)` (densities) or `S = [0, 1]` (occupancy frequencies),
under their assumptions (A1)–(A4), among them that `d` is nonnegative and column stochastic and
that `s_i`, `f_i` and `m_i` are continuous and positive on `S`.

## Sources

- Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1, the right-hand side of equation (2.1).
