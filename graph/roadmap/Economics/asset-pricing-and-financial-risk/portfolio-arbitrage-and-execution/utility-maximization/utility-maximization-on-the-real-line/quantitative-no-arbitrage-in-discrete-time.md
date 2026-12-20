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

## Expansion

- Prove that, for a fixed sequence $\delta_n\downarrow0$ and every $n$, the essential infimum of $P(\langle p,\Delta S_{t+1}\rangle<-\delta_n\mid\mathcal F_t)$ over $p\in\tilde\Xi_t$ is attained by some $p^*_n\in\tilde\Xi_t$ (Rásonyi and Stettner, 2005, proof of Proposition 3.3).
- Prove that, under (NA), the sets $A_n$ on which that essential infimum is $0$ decrease to a null set (Rásonyi and Stettner, 2005, proof of Proposition 3.3).

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 3, Proposition 3.3 and its proof, and Proposition 3.2.
