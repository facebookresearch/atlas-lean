# Order-statistic p-value

For a sample `p : Fin n → ℝ` and a `0`-based index `i : Fin n`,
the binomial upper tail `binomTail n (i + 1)` evaluated at the `(i + 1)`-th smallest value
`orderStatistic p i` (counted with multiplicity):
`∑_{l = i + 1}^{n} C(n, l) y^l (1 - y)^(n - l)` at `y = orderStatistic p i`.

## Sources

- Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (aggregation of the P-values of a node by the distribution function of their ith order statistic, Eq. (2)).
