# General Markov mutation along branches and the law of sample types

Let $Q$ be a rate matrix on a finite set of types with stationary law $\pi$. Given a coalescent genealogy, types evolve along each branch of length $t$ by the transition matrix $e^{t (\theta/2) Q}$, independently on different branches, and the type at the root has law $\pi$. Then the law of the types of the sample is the expectation, over the genealogy, of the product over branches of the transition probabilities along the tree, summed over the types of the internal nodes.

If $Q$ is reversible with respect to $\pi$, two samples whose pair coalescence time is $\tau$ are of the same type with probability

$$\mathbb{P}(\text{identical in state}) = \sum_i \pi_i\, \mathbb{E}\bigl[(e^{\theta \tau Q})_{ii}\bigr].$$

## Depends on

- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Detailed balance for a rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)
- [Ranked labeled history](../../ranked-labeled-histories-of-coalescent-trees/ranked-history.md)
- [Branch lengths of a Kingman genealogy](../poisson-mutation-on-the-kingman-genealogy/kingman-branch-length.md)
- [Joint distribution of the states at all vertices of a rooted tree](../../../phylogenetics/phylogenetic-invariants/general-markov-flattening/tree-joint.md)
- [Joint distribution of the leaf states](../../../phylogenetics/phylogenetic-invariants/general-markov-flattening/leaf-dist.md)
- [Coalescence time of two sampled genes](pair-coal-time.md)

## Proof depends on

- [Transition function of a rate matrix is stochastic](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Branch lengths depend measurably on the epoch lengths](../poisson-mutation-on-the-kingman-genealogy/measurable-kingman-branch-length.md)
- [Invariance under the semigroup](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/vec-mul-eq-zero-iff-forall-vec-mul-ctmc.md)
- [The separating path has length twice the apart epochs' positive parts](sum-pair-path-branch-length.md)
- [Coalescence time is a measurable function of the genealogy](measurable-pair-coal-time.md)
- [Detailed balance propagates to the transition function](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/ctmc-transition.md)
- [Chapman–Kolmogorov equation for the transition semigroup](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-add.md)
- [Conditional expectation preserves integrals over events in the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Expansion

1. The sample-type law as the average over genealogies of the tree likelihood with root law $\pi$.
2. The two-sample probability of identity in state for reversible $Q$, averaged over the pair coalescence time.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6> (finite sites).
