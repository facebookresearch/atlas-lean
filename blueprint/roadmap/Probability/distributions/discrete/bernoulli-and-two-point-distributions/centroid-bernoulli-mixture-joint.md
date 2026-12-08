# Joint law of component and vector in a mixture

For mixing proportions `π` on a set `κ`
of components with a measurable structure, centroids `μ k` and dispersions `ε k : ι → [0, 1]`,
this is the measure on `κ × (ι → Bool)`
`∑ k, π k • (Measure.dirac k).prod (centroidBernoulli (μ k) (ε k))`, written as `Measure.sum`
over `κ`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Partitioning of the P/A matrix" (partition variables `Z_i`).
