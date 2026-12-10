# Linear sets need `2n (1 - ε)` bits (`σ = 4`)

Over a `4`-letter alphabet and for every
`ε > 0` there are `n` and `k` such that every navigational data structure for linear sets of
`k`-mers stores some linear set `S` of exactly `n` `k`-mers in at least `2n (1 - ε)` bits.
The proof takes `k = n + 1` with `n ε ≥ 1` in
`exists_two_mul_sub_two_le_length_of_isLinearNavigationalStructure`; the source builds its
witnesses with `k` logarithmic in `n` instead, by a counting argument.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 6, Theorem 2 (here `n` and `k` do not depend on the structure).
