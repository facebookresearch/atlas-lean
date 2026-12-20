# Quantitative no-arbitrage in discrete time

In the setting of the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md), let $D_{t+1}$ be the smallest affine subspace containing the support of the regular conditional distribution of $\Delta S_{t+1}$ given $\mathcal F_t$, and let $\tilde\Xi_t$ be the set of $\mathcal F_t$-measurable $p$ with $p \in D_{t+1}$ and $|p| = 1$ on $\{D_{t+1} \ne \{0\}\}$. If (NA) holds, then for each $t$ there are $\mathcal F_t$-measurable $\beta_t, \kappa_t > 0$ with

$$P(\langle p, \Delta S_{t+1} \rangle < -\beta_t \mid \mathcal F_t) \ge \kappa_t$$

almost surely on $\{D_{t+1} \ne \{0\}\}$ for every $p \in \tilde\Xi_t$.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Convergent random subsequences](../one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)
- [Conditional-support affine hulls are vector subspaces under no-arbitrage](conditional-support-affine-hulls-are-vector-subspaces-under-no-arbitrage.md)
- [The essential infimum of conditional loss probabilities is attained](conditional-loss-probability-infimum-is-attained.md)
- [Zero sets of conditional loss-probability infima decrease to a null set](conditional-loss-infimum-zero-sets-decrease-to-null.md)

## Expansion

When the conditional support hull is almost surely nonzero, the [fixed-threshold essential infimum is attained](conditional-loss-probability-infimum-is-attained.md) and its [zero sets decrease to a null set](conditional-loss-infimum-zero-sets-decrease-to-null.md) as the thresholds decrease to zero. It remains to pass to the general nonzero-hull event and to show how the first positive essential infimum gives one measurable positive probability bound for all directions.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 3, Proposition 3.3 and its proof, and Proposition 3.2.
