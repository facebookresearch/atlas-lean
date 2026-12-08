# Probability of one sample

For a sample size `n`, mixing proportions `π` on a finite set
of components, centroids `μ k`, dispersions `ε k : ι → [0, 1]` and binary vectors
`X : Fin n → ι → Bool`, the sample law gives `{X}` the probability

$$\prod_{i < n} \sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|X_{ij} - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |X_{ij} - \mu_{kj}|}.$$

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" and "Selection of the optimal number of partitions (K)" (log-likelihood display).
