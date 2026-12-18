# Pair-coalescence probability as an offspring factorial moment

Let $N\ge 2$ be the population size of a Cannings model, and let $\nu_1$ be the offspring count of parent $1$. If $c_N$ is the probability that two children drawn uniformly without replacement have the same parent, then

$$c_N=\frac{\mathbb E[\nu_1(\nu_1-1)]}{N-1}.$$

The expectation is over the one-generation reproduction law.

## Depends on

- [Cannings model of a haploid population](cannings-model.md)
- [Coalescence probability of a Cannings model](coal-prob.md)
- [Offspring numbers of a parent map](offspring.md)
- [Expectation under a Cannings model](expect.md)

## Proof depends on

- [Sampling probability for a specified tuple of parents](specified-parent-tuple-prob.md)
- [Exchangeable offspring numbers](expect-offspring-comp-perm.md)

## Sources

- M. Möhle and S. Sagitov, "A classification of coalescent processes for haploid exchangeable population models", Ann. Probab. 29 (2001), 1547–1562, doi:10.1214/aop/1015345761, Section 1, equation (4), p. 1548.
