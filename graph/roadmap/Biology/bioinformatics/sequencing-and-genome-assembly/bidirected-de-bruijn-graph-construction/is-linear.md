# Linear set of `k`-mers

A set `S` of `k`-mers is linear when there is a string `x`
whose `(k - 1)`-mers are pairwise distinct and whose `k`-mers (the base `DeBruijn.kmers`) form
`S`. For `k ≥ 1` the node-centric de Bruijn graph of a nonempty linear set is a single unitig
(`IsLinear.exists_isUnitig`).

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 3.
