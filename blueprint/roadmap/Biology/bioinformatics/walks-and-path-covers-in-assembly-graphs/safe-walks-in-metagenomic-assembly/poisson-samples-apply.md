# Probability of the samples on one edge

For a rate `λ ≥ 0`, a law `μ` on `α` and a list
`l` of length `|l|`, `poissonSamples λ μ l = ofReal (exp (-λ) λ ^ |l| / |l|!) * (l.map μ).prod`,
the Poisson mass of `|l|` times the product of the masses `μ a` of the entries `a` of `l`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.1, equations (1)–(2).
