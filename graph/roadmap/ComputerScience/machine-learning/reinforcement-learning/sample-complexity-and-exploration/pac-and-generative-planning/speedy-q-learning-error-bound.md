# Sup-norm error bound for speedy Q-learning

From an initial action-value function bounded by $V_{\max} = R_{\max}/(1-\gamma)$, synchronous speedy Q-learning run for $T$ iterations is, with probability at least $1-\delta$, within $2\beta^2 R_{\max}\bigl(\gamma/T + \sqrt{2\log(2n/\delta)/T}\bigr)$ of the optimal action-value function in the supremum norm, where $\beta = 1/(1-\gamma)$ and $n$ is the number of state-action pairs.

Let the Markov decision process $M$, the set $Z$ of its $n$ state-action pairs, $R_{\max}$, $\gamma$ and the iterates $Q_k$ be as for [synchronous speedy Q-learning](synchronous-speedy-q-learning.md), let $\beta = 1/(1-\gamma)$ and $V_{\max} = \beta R_{\max}$, and write $\|Q\| = \max_{(x, a) \in Z} \lvert Q(x, a) \rvert$ for the supremum norm of an action-value function. Let $\mathcal{T}$ be the [Q-function Bellman optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-optimality-operator.md),

$$
(\mathcal{T} Q)(x, a) = r(x, a) + \gamma \sum_{y \in X} P(y \mid x, a) \max_{b \in A} Q(y, b),
$$

and $Q^*$ the [optimal action-value function](../../temporal-difference-learning/return-based-off-policy-learning/optimal-action-value-fixed-point.md), the unique action-value function with $\mathcal{T} Q^* = Q^*$. Suppose that the initial action-value function satisfies $\|Q_0\| \le V_{\max}$. Then for every integer $T \ge 1$ and every $\delta \in (0, 1)$, with probability at least $1 - \delta$,

$$
\|Q^* - Q_T\| \le 2\beta^2 R_{\max}\Bigl(\frac{\gamma}{T} + \sqrt{\frac{2\log(2n/\delta)}{T}}\Bigr),
$$

where $\log$ is the natural logarithm.

## Depends on

- [Synchronous speedy Q-learning](synchronous-speedy-q-learning.md)
- [Q-function Bellman optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-optimality-operator.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/optimal-action-value-fixed-point.md)

## Proof depends on

- [The optimal action value is the unique fixed point of the Q-function optimality operator](../../temporal-difference-learning/return-based-off-policy-learning/optimal-action-value-fixed-point.md)
- [Action values are $\gamma$-Lipschitz in the value estimate](../../../../heuristic-search-and-planning/value-iteration/abs-q-value-sub-le.md)
- [Conditional Hoeffding lemma](../../../../../Probability/concentration-inequalities/azuma-s-inequality/has-cond-subgaussian-mgf-of-mem-icc-of-c.md)
- [Two-sided time-uniform linear boundary for conditionally sub-Gaussian increments](../../../../../Probability/concentration-inequalities/adaptive-martingale-tail-bounds/measure-real-exists-le-abs-sum-of-has-co.md)

## Sources

- M. Gheshlaghi Azar, R. Munos, M. Ghavamzadeh and H. J. Kappen, *Speedy Q-Learning*, Advances in Neural Information Processing Systems 24 (NIPS 2011), <https://papers.nips.cc/paper_files/paper/2011/hash/ab1a4d0dd4d48a2ba1077c4494791306-Abstract.html>: Section 2 (the setting, Assumption 1, $\mathcal{T}$ and $Q^*$, p. 2), Section 3.2, Theorem 1 (p. 4), and its proof in Section 4, Lemmas 1–4 (pp. 6–8). Theorem 1 does not bound $Q_0$, but its proof uses Lemma 1 (stability, p. 6) and Lemma 3 (error propagation, p. 7), each of which assumes that "the initial action-value function $Q_0 = Q_{-1}$ is uniformly bounded by $V_{\max}$"; hence the hypothesis $\|Q_0\| \le V_{\max}$ here. The source's maximal Hoeffding–Azuma inequality (Lemma 4, p. 8) is used for the martingales of the estimation errors, whose increments are bounded by $2V_{\max}$.
