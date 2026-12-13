# Membership data structure for `k`-mer sets

A constructor `const`, mapping a set of
`k`-mers to a bit string, and a query `mem`, mapping a bit string and a `k`-mer to a Boolean,
such that for every set `S ⊆ Σ^k` and every `k`-mer `x ∈ Σ^k`, `mem (const S) x` is `true`
exactly when `x ∈ S` (membership is answered without errors).

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 4.
