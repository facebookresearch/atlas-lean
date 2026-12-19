# Steel-Matsen persistence of the Bayesian star paradox

For data from a three-taxon star tree, Bayesian posterior probabilities of the three resolved trees do not settle near one third as sequences grow: with probability bounded away from zero one resolution receives posterior probability close to one.

Consider three taxa, the two-state symmetric model with a molecular clock, and data of $N$ i.i.d. sites generated on the ultrametric star tree of positive height (internal edge of length $0$). Let the prior put equal mass on the three rooted resolved clock topologies and, on each, a continuous density on (internal edge length, height) that is positive on a neighbourhood of the star parameters; let $\pi_N(\tau)$ be the posterior probability of resolution $\tau$.

**Theorem (Steel–Matsen, 2007).** Under the hypotheses above, for every $\varepsilon\in(0,1)$ there is $\delta>0$ such that, for all sufficiently large $N$,

$$
\mathbb P\Big(\max_{\tau}\pi_N(\tau)>1-\varepsilon\Big)\ge\delta .
$$

The molecular clock is essential: without it, the three rooted resolutions induce the same unrooted model and symmetric priors can give posterior probability exactly one third to each.

## Depends on

None.

## Proof depends on

- [Symmetric two-state model on a branch](../../distance-methods/pulley-principle-logdet-distances-and-felsenstei/two-state.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Three-taxon star tree, resolved alternatives and Bayesian posterior.
2. Limit distribution of posterior probabilities as sequence length grows.
3. Non-uniform limit and persistence for finite long sequences.

## Sources

- [M. Steel and F. A. Matsen, *The Bayesian "Star Paradox" Persists for Long Finite Sequences*, Molecular Biology and Evolution (2007)](https://doi.org/10.1093/molbev/msm028)
