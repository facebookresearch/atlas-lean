# Fudenberg-Imhof imitation processes in the small-mutation limit

For imitation processes with rare mutations, the limit stationary distribution lives on monomorphic states and equals that of an embedded chain whose rates are mutation probabilities times pairwise fixation probabilities.

Let a finite population of size $N$ play a game with $K$ pure strategies under an imitation process with mutations: in each period players imitate according to a Markov rule, and independently each newborn mutates to strategy $j$ with probability $\varepsilon\mu_{ij}$, where $\mu$ is an irreducible mutation matrix. Assume that without mutation, the process restricted to any set of strategies is absorbed in a monomorphic state with probability one. Let $\rho_{ij}$ be the probability that a single $j$-mutant in an all-$i$ population leads to fixation of $j$.

**Theorem (Fudenberg and Imhof, 2006).** As $\varepsilon \to 0$ the stationary distributions $\pi_\varepsilon$ converge to a distribution $\pi^*$ concentrated on the $K$ monomorphic states, and $\pi^*$ is the unique stationary distribution of the embedded chain on strategies with transition rates

$$
\Lambda_{ij} = \mu_{ij}\,\rho_{ij} \quad (i \ne j), \qquad \pi^*\Lambda = \pi^*\operatorname{diag}\Bigl(\sum_{j \ne i}\Lambda_{ij}\Bigr).
$$

This justifies the widely used small-mutation approximation, which reduces many-strategy dynamics to fixation probabilities in two-strategy subpopulations.

## Depends on

None.

## Proof depends on

- [Markov chain tree theorem](../../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/tree-weight-vec-mul-eq-zero.md)
- [Absorption probabilities of finite Markov chains](../../../../../Probability/markov-chains/absorption-probabilities-of-finite-markov-chains/measure-real-exists-eq-absorption-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Imitation processes with rare mutations as perturbed Markov chains.
2. Concentration of the stationary distributions on monomorphic states.
3. Identification of the limit with the embedded chain defined by pairwise fixation probabilities.

## Sources

- [D. Fudenberg and L. A. Imhof, *Imitation processes with small mutations*, J. Econom. Theory 131 (2006), 251-262](https://doi.org/10.1016/j.jet.2005.04.006)
