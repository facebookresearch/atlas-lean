# The mobile-expenditure ratio is an increasing bijection

In [Krugman's core–periphery model](krugman-core-periphery-model.md), for $\lambda \in [0, 1)$ let $M(\lambda) = \lambda w_1/((1 - \lambda)w_2)$, computed at the [instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md) at $\lambda$: the ratio of skilled workers' expenditure in region 1 to that in region 2.

**Theorem.**

1. $M$ is continuous and strictly increasing on $[0, 1)$, $M(0) = 0$, and $M(\lambda) \to \infty$ as $\lambda \to 1^-$. Hence $M$ is an increasing bijection of $[0, 1)$ onto $[0, \infty)$, and $M(1/2) = 1$.
2. Skilled workers' expenditure in region 1, $\lambda w_1 = M(\lambda)/(1 + M(\lambda))$, is strictly increasing in $\lambda$ on $[0, 1)$.


## Depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)

## Proof depends on

- [The natural state space of the core–periphery model](natural-state-space.md)
- [The symmetric steady state of the core–periphery model](symmetric-steady-state.md)
- [Constant mobile expenditure in the core–periphery model](constant-mobile-expenditure.md)
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.6, Lemma 2(a) and Lemma 3, p. 215, and fn. 21; proofs in Appendix 1, pp. 231–232 ((51), (54)–(56)). The published page prints $M\colon [0, 1] \to [0, +\infty)$; this page uses the domain $[0, 1)$, because $M(1)$ is not finite. The injectivity argument is this page's: it determines the wage ratio from the unique solution of the natural system, in place of the source's proof by contradiction. Part 2 is the expenditure form of the source's fn. 21 remark. Lemma 2(b) (a positive derivative at $\lambda = 1/2$) is not stated. Read in the published version.
