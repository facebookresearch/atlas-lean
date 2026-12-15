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

None.

## Expansion

- Define continuous-time finite-state Markov chain with transition rates (used without definition in Gravel 2012, *Genetics* 191, Model 2 and Figure 3(a); arXiv:1202.4811v2, pp. 10–11).
- Prove that resetting a two-state label at the points of a homogeneous rate-$T$ Poisson process to independent $\mathrm{Bernoulli}(\alpha)$ values defines a stationary continuous-time two-state Markov chain with total jump rate $T$, jump law $\mathrm{Bernoulli}(\alpha)$, and effective transition rates $0 \to 1: \alpha T$ and $1 \to 0: (1-\alpha)T$ (asserted without proof in Gravel 2012, *Genetics* 191, Model 2, "Tract length distribution"; arXiv:1202.4811v2, pp. 10–11).

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, Model 2 and Figure 3(a); <https://arxiv.org/abs/1202.4811>, pp. 10–11 of arXiv v2.
