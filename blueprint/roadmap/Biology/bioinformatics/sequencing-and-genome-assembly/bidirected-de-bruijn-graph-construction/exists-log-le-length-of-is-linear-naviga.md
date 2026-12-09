# Navigational lower bound for linear sets, `⌊log₂ σ^{n - 1}⌋` bits

Let the alphabet have
`σ ≥ 2` letters and `n ≥ 1`. Every navigational data structure for linear sets of
`(n + 1)`-mers stores some linear set `S` of exactly `n` `(n + 1)`-mers in at least
`⌊log₂ σ^{n - 1}⌋` bits (`Nat.log 2` is the floor of the base-2 logarithm). The witnesses are
the `σ^{n - 1}` sets of `(n + 1)`-mers of the strings `A^n T y`, `|y| = n - 1`, whose `n`-mers
are pairwise distinct; two of them are told apart by the forward neighbour of the `k`-mer where
the strings first differ. Here `A` and `T` are any two distinct letters.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 6 (with other witnesses).
