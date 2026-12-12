# Taming the monster: oracle-efficient optimal contextual bandits

Agarwal, Hsu, Kale, Langford, Li and Schapire gave a contextual bandit algorithm with statistically optimal regret over a finite policy class that needs only about the square root of the horizon calls to a cost-sensitive classification oracle.

**Theorem (Agarwal–Hsu–Kale–Langford–Li–Schapire, 2014).** Consider the stochastic contextual bandit problem with $K \ge 2$ actions: in each round $t = 1, \ldots, T$ a pair $(x_t, r_t)$ is drawn i.i.d. from an unknown distribution on contexts and reward vectors in $[0, 1]^K$, the learner observes $x_t$, chooses an action $a_t$ and observes only $r_t(a_t)$. Let $\Pi$ be a nonempty finite set of policies $\pi : X \to [K]$ and let the regret be $\max_{\pi \in \Pi}\sum_t r_t(\pi(x_t)) - \sum_t r_t(a_t)$. There is an algorithm (ILOVETOCONBANDITS) that, given access to an oracle solving cost-sensitive classification problems over $\Pi$, has with probability at least $1 - \delta$ regret

$$
O\left(\sqrt{KT\ln\frac{T|\Pi|}{\delta}} + K\ln\frac{T|\Pi|}{\delta}\right)
$$

and makes $\tilde O\bigl(\sqrt{KT/\ln(|\Pi|/\delta)}\bigr)$ oracle calls over all $T$ rounds (in its epoch-based variant).

## Expansion

The algorithm maintains, in epochs of doubling length, a sparse distribution $Q$ over policies solving an optimization problem (OP) with two constraints: low empirical regret of $Q$ weighted by the policies' estimated regrets, and low variance of the importance-weighted reward estimates for every policy. A coordinate-descent procedure finds such a $Q$ with few oracle calls, each call returning the policy that most violates the variance constraint. Freedman's inequality for the importance-weighted estimates and the two constraints give the regret bound, and the oracle-call count follows from a potential argument bounding coordinate-descent iterations per epoch.

Key unstated prerequisites needed before this node is ready for formalization:

- Stochastic contextual bandits with finite policy classes and importance-weighted reward estimates.
- The optimization problem (OP) with empirical-regret and variance constraints, solved by coordinate descent with a cost-sensitive classification oracle.
- Freedman's martingale inequality.

## Depends on

- [Optimal contextual bandits from online regression oracles](squarecb-regression-oracle-reduction.md)

## Proof depends on

- [Optimal contextual bandits from online regression oracles](squarecb-regression-oracle-reduction.md)
- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../online-learning-and-boosting/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, "Taming the monster: a fast and simple algorithm for contextual bandits", Proceedings of the 31st International Conference on Machine Learning (ICML 2014), PMLR 32(2), 1638–1646, [proceedings.mlr.press](https://proceedings.mlr.press/v32/agarwalb14.html) (Theorem 2 for the regret and the oracle-complexity theorem).
