# Quantitative no-arbitrage in discrete time

In the setting of the [discrete-time utility maximization problem](discrete-time-utility-maximization-problem.md), let $D_{t+1}$ be the smallest affine subspace containing the support of the regular conditional distribution of $\Delta S_{t+1}$ given $\mathcal F_t$, and let $\tilde\Xi_t$ be the set of $\mathcal F_t$-measurable $p$ with $p \in D_{t+1}$ and $|p| = 1$ on $\{D_{t+1} \ne \{0\}\}$. If (NA) holds, then for each $t$ there are $\mathcal F_t$-measurable $\beta_t, \kappa_t > 0$ with

$$P(\langle p, \Delta S_{t+1} \rangle < -\beta_t \mid \mathcal F_t) \ge \kappa_t$$

almost surely on $\{D_{t+1} \ne \{0\}\}$ for every $p \in \tilde\Xi_t$.

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Existence of regular conditional distributions (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Convergent random subsequences](../one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)
- [Conditional-support affine hulls are vector subspaces under no-arbitrage](conditional-support-affine-hulls-are-vector-subspaces-under-no-arbitrage.md)

## Expansion

Establish the conclusion on $\{D_{t+1} \ne \{0\}\}$ also when $\{D_{t+1} = \{0\}\}$ has positive probability; the proof of Proposition 3.3 supposes $D_{t+1} \ne \{0\}$ almost surely.

For the threshold $\beta_t$ constructed in the proof of Proposition 3.3, prove that $P(\langle p, \Delta S_{t+1} \rangle < -\beta_t \mid \mathcal F_t) > 0$ almost surely on $\{D_{t+1} \ne \{0\}\}$ for every $p \in \tilde\Xi_t$; the proof asserts this as easy to see. Construct a single positive $\mathcal F_t$-measurable $\kappa_t$ giving the displayed lower bound for every $p \in \tilde\Xi_t$ (Proposition 3.3, equation (6)); the final display of that proof states strict positivity for each direction without constructing a common bound. Prove the converse implication to (NA) asserted after that proof.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 3, Proposition 3.3 and its proof, and Proposition 3.2.
