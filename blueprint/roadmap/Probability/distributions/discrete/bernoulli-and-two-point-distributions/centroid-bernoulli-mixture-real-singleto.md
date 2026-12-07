# Probability of one vector under a mixture

For mixing proportions `π` on a finite set of
components, centroids `μ k` and dispersions `ε k : ι → [0, 1]`, the mixture gives the binary vector
`x` the probability

$$\sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|}.$$

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
