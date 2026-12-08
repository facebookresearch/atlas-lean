# Anytime regret bound for UCB1

Let $K \ge 1$ and let $\nu = (P_1, \dots, P_K)$ be a [stochastic bandit](../canonical-bandit-model/stochastic-bandit.md)
whose reward laws give mass $1$ to $[0, 1]$, with [means](../canonical-bandit-model/mean.md) $\mu_1, \dots, \mu_K$,
[largest mean](../canonical-bandit-model/max-mean.md) $\mu^* = \max_j \mu_j$ and gaps $\Delta_j = \mu^* - \mu_j$. The
policy UCB1 plays the arms $1, \dots, K$ in this order in its first $K$ plays and then, after $t$ plays, the least arm
$j$ maximizing $\bar x_j + \sqrt{2 \ln t / n_j}$, where $n_j$ is the number of plays of arm $j$ so far and $\bar x_j$
the mean of their rewards. For every $n \ge 0$, its [regret](../canonical-bandit-model/regret.md) after $n$ plays in the
[canonical bandit model](../part-02/stochastic-k-armed-bandits-canonical-history-law-and-regret.md) satisfies

$$
R_n \le 8 \sum_{i : \mu_i < \mu^*} \frac{\ln n}{\Delta_i} + \Big(1 + \frac{\pi^2}{3}\Big) \sum_{j=1}^K \Delta_j,
$$

with $\ln 0$ read as $0$ for $n = 0$, where $R_0 = 0$. For $K = 1$ every gap is $0$ and the bound reads $R_n \le 0$.

The history of the canonical model has the law of the
[reward-stack model](../part-02/reward-stack-model-of-a-stochastic-bandit.md)
([equality in law](equality-in-law-of-the-reward-stack-and-canonical-bandit-models.md)), in which the rewards of each
arm are independent and identically distributed and independent across arms, as in the source. The source states the
bound for $K > 1$ arms with reward distributions supported in $[0, 1]$, after any number $n$ of plays, with $\ln n$
defined for $n \ge 1$. Its UCB1 plays each arm once and then an arm maximizing the index, without fixing the order of
the first plays or the ties. The statement here takes $K \ge 1$ and every $n \ge 0$, and fixes the order of the first
plays and the ties of UCB1, a case of the source's policy.

## Sources

- P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit problem*, Machine Learning 47 (2002) 235–256, Theorem 1 and Figure 1. <https://homes.di.unimi.it/~cesa-bianchi/Pubblicazioni/ml-02.pdf>
