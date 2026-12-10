# Navigational data structure for linear sets

A constructor `const` and a query
`neighb` such that for every linear set `S` of `k`-mers (`IsLinear k S`) and every `x ∈ S`,
`neighb (const S) x = extensions x ∩ S`; nothing is required on sets that are not linear.

## Sources

- R. Chikhi, A. Limasset, S. Jackman, J. T. Simpson and P. Medvedev, *On the representation of de Bruijn graphs*, J. Comput. Biol. 22(5) (2015) 336–352 (arXiv:1401.5383v4), Section 6.
