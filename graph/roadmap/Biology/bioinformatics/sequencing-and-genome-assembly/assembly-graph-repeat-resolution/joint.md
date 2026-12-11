# Joint weight of a partition and a pattern

For parameters `θ`, a pattern `x : G → Bool`
and a partition `k`, this is `(θ.weight k).toReal` times
`centroidBernoulliWeight (θ.centroid k) (θ.dispersion k) x`, that is
$\pi_k \prod_{j} \varepsilon_{kj}^{|x_j - \mu_{kj}|} (1 - \varepsilon_{kj})^{1 - |x_j - \mu_{kj}|}$,
the summand of the mixture formula.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model", first display.
