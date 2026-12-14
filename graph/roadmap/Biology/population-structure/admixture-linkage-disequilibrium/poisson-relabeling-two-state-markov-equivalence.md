# Equivalence of Poisson relabeling and a two-state spatial Markov chain

In the [stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md),
fix a recombination-exposure parameter $T>0$ per Morgan and an ancestry
proportion $\alpha\in[0,1]$. Removing candidate relabeling points of its
[Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
whose new label agrees with the current label leaves the ancestry
trajectories unchanged. Retaining only points whose new label differs
from the current label yields a stationary continuous-space two-state
Markov chain with transition rates

$$
0\to1:\ \alpha T,\qquad
1\to0:\ (1-\alpha)T
$$

and stationary marginal given by the [Bernoulli distribution](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md) $\mathrm{Bernoulli}(\alpha)$.

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Bernoulli distribution on the Booleans](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-measure.md)

## Proof depends on

- Rate-$T$ Poisson candidate points and independent Bernoulli$(\alpha)$ relabeling
- Poisson thinning and exponential waiting times
- [Detailed balance](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)
- [A stationary initial law makes the chain a stationary process](../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/stationary-initial-law-gives-a-stationary-process.md)

## Expansion

Prove that removing self-transitions from the rate-$T$ Poisson candidate relabeling process preserves ancestry trajectories. Apply Poisson thinning with independent $\mathrm{Bernoulli}(\alpha)$ labels to obtain transition rates $\alpha T$ ($0\to 1$) and $(1-\alpha)T$ ($1\to 0$). Verify stationary balance for the $\mathrm{Bernoulli}(\alpha)$ marginal.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Model 2 and Figure 3(a), pp. 10–11 of arXiv v2.
