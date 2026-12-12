# First mixture law `P₀`

On `Fin L` (the counts `0, …, L - 1`),
`lwiseP0 L p i = (1 - p) binomialMass (L - 1) p i + p binomialMass (L - 1) (1 - p) i`, the
mixture `(1 - p) Binomial(L - 1, p) + p Binomial(L - 1, 1 - p)`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Theorem 5, equation (15).
