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

and stationary marginal $\mathrm{Bernoulli}(\alpha)$.

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- Rate-$T$ Poisson candidate points and independent Bernoulli$(\alpha)$ relabeling
- Poisson thinning and exponential waiting times
- Two-state stationary balance equations

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Model 2 and Figure 3(a), pp. 10–11 of arXiv v2.
