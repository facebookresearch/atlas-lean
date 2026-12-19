# Zero sets of conditional loss-probability infima decrease to a null set

**Lemma (Rásonyi and Stettner, Section 3, proof of Proposition 3.3).** Consider a finite-horizon discrete-time market with probability measure $P$, an $\mathbb R^d$-valued price process $S$ with $d\ge 1$, and terminal date $T$. Assume no-arbitrage: any predictable strategy with zero initial capital and almost surely nonnegative terminal wealth has zero terminal wealth almost surely. Fix a date $0\le t<T$, let $\mathcal F_t$ be the information at that date, and set $Y=S_{t+1}-S_t\in\mathbb R^d$. Let $D$ be the affine hull of the support of a regular conditional law of $Y$ given $\mathcal F_t$, and suppose $D\ne\{0\}$ almost surely. Write $\tilde\Xi_t$ for the $\mathcal F_t$-measurable random vectors $p$ such that $p\in D$ and $|p|=1$ almost surely. Here $|\cdot|$ and $\langle\cdot,\cdot\rangle$ are the Euclidean norm and inner product on $\mathbb R^d$, respectively.

For a deterministic sequence $(\delta_n)_{n\ge 1}$ of positive real numbers decreasing to zero, put

$$m_n=\operatorname*{ess\,inf}_{p\in\tilde\Xi_t}P(\langle p,Y\rangle<-\delta_n\mid\mathcal F_t).$$

With measurable versions of $m_n$ chosen so that $A_n=\{m_n=0\}$ are decreasing, their intersection is null:

$$P\left(\bigcap_{n\ge 1}A_n\right)=0.$$

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Measurability of the affine hull of a conditional support](../one-step-and-dynamic-programming-lemmas/measurability-of-the-affine-hull-of-a-conditional-support.md)

## Proof depends on

- [The essential infimum of conditional loss probabilities is attained](conditional-loss-probability-infimum-is-attained.md)
- [Convergent random subsequences](../one-step-and-dynamic-programming-lemmas/convergent-random-subsequences.md)
- [Fatou's lemma](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Conditional-support affine hulls are vector subspaces under no-arbitrage](conditional-support-affine-hulls-are-vector-subspaces-under-no-arbitrage.md)

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, [IMS electronic reprint (arXiv:math/0505243v1)](https://arxiv.org/pdf/math/0505243v1), Section 3, proof of Proposition 3.3, p. 6 for the definition of $A_n$ and p. 7 for the proof that the decreasing intersection is null.
