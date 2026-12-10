# Probability of a pattern

For parameters `θ` and a pattern `x : G → Bool`, `θ.law` gives
`{x}` the probability

$$\sum_{k} \pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|}
  (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|},$$

the marginal `∑ k, joint θ x k` of the joint weight.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
