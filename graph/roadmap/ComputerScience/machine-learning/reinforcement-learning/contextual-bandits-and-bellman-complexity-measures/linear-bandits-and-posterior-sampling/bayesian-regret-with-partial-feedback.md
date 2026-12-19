# Bayesian regret with partial feedback

Let $\mathcal A$ be a nonempty finite set of actions and $\mathcal Y$ a subset of a finite-dimensional Euclidean space. Draw a law $p^*$ from a prior on a family $\mathcal P$ of probability laws on $\mathcal Y^{\mathcal A}$. Given $p^*$, the vectors $Y_t=(Y_{t,a})_{a\in\mathcal A}$ for rounds $t=1,2,\ldots$ are independent with common law $p^*$. The known measurable reward function $R:\mathcal Y\to\mathbb R$ satisfies $\sup R-\inf R\le 1$.

For $p\in\mathcal P$ write $p_a$ for the marginal at $a$. Let $A^*$ be an optimal action: a random variable with values in $\mathcal A$, determined by $p^*$, that is a maximizer of $\int R(y)\,p^*_a(dy)$ over $a\in\mathcal A$. The maximizer need not be unique.

At round $t$ the policy chooses $A_t$ and observes $Y_{t,A_t}$. Write $\mathcal F_t=\sigma((A_s,Y_{s,A_s}):1\le s<t)$ for the history before the choice. The action $A_t$ is measurable with respect to $\sigma(\mathcal F_t,U_t)$, where each $U_t$ is independent of the collection consisting of $p^*$, all outcome vectors and the $U_s$ for $s\ne t$. The policy $\pi$ specifies the conditional laws $\pi_t$ of $A_t$ given $\mathcal F_t$.

For a positive integer $T$, the **Bayesian regret** of $\pi$ over $T$ rounds is

$$
B_T(\pi)=\mathbb E\!\left[\sum_{t=1}^T \bigl(R(Y_{t,A^*})-R(Y_{t,A_t})\bigr)\right],
$$

where the expectation includes the prior draw, the outcomes and the policy's randomization.

## Depends on

- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution (measure-valued family)](../../../../../Probability/foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

None.

## Sources

- D. Russo and B. Van Roy, [*An Information-Theoretic Analysis of Thompson Sampling*](https://jmlr.org/papers/volume17/14-087/14-087.pdf), Journal of Machine Learning Research 17(68), 1-30 (2016), §2, pp. 6-7, (3)-(4), randomized policies and Assumptions 1-2.
