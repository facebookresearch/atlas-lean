# Navigational lower bound `(c - ε) n`

Let the alphabet have `4` letters, let
`c = 8 - 3 log₂ 3 ≈ 3.245` and `ε > 0`. There is a `k` such that every navigational data
structure for `k`-mers stores some nonempty set `S` of `n = |S|` `k`-mers in at least
`(c - ε) n` bits.

The witnesses are the forest family of the source: for `k = 2ℓ` and `m = 4^{ℓ - 1}`, the
`k`-mers `A^{ℓ - i} T α` (`|α| = ℓ + i - 1`) of levels `0 ≤ i ≤ ℓ`, all `m` roots of level `0`
and, at each level `i ≥ 1`, `m` of the `4m` forward extensions of the previous level. These
`C(4m, m) ^ ℓ` sets of `m (ℓ + 1)` `k`-mers are pairwise told apart by the forward neighbours
of a common `k`-mer. Here `A` and `T` are any two distinct letters.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 5, Theorem 1 (here `k` does not depend on the structure).
