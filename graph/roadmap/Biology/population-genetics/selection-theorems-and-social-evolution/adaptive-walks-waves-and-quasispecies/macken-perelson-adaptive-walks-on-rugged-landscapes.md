# Macken–Perelson length of random adaptive walks on uncorrelated landscapes

On an uncorrelated rugged fitness landscape, an adaptive walk that moves to a uniformly chosen fitter neighbour reaches a local optimum after a number of steps of order the logarithm of the neighbourhood size; Macken and Perelson derived this walk-length law.

Let every genotype have $D \ge 2$ one-mutant neighbours, let fitnesses be independent draws from a continuous distribution, and assume as a modelling approximation that the neighbours of each newly reached genotype, other than the genotype just left, are fresh independent draws. Start at a uniformly random genotype and move to a uniformly chosen fitter neighbour until none exists.

**Theorem (Macken and Perelson, 1989).** Under the hypotheses above, with $g \in (0,1)$ the probability that a random genotype is fitter than the current one, the first step occurs with probability $1 - (1-g_0)^D$ and later steps with probability $1 - (1-g)^{D-1}$, the next value of $g$ is uniform on $(0, g)$ given a step, and the number of steps $T$ satisfies

$$
\mathbb{E}[T] = \log D + O(1) \qquad (D \to \infty),
$$

the walk stopping once $g$ is of order $1/D$. The authors also give the distribution of $T$ and the expected rank of the local optimum reached.

## Depends on

None.

## Proof depends on

- [Probability integral transform](../../../../Probability/distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uncorrelated landscape, fresh-neighbourhood approximation and the random fitter-neighbour rule.
2. Reduction to uniform exceedance probabilities and the Markov chain for $g$.
3. Asymptotics of the walk length.

## Sources

- [C. A. Macken and A. S. Perelson, *Protein evolution on rugged landscapes*, Proc. Natl. Acad. Sci. USA 86 (1989), 6191–6195](https://doi.org/10.1073/pnas.86.16.6191)
