# UCB-E

Let $K \ge 2$, let $a > 0$ and let $n \ge K$ be a number of rounds. Consider $K$ arms with rewards in $[0, 1]$: for
$1 \le i \le K$ the rewards $X_{i,1}, X_{i,2}, \dots$ of arm $i$ are i.i.d. with a law $\nu_i$ on $[0, 1]$, the rewards of
distinct arms are independent of each other, and the $s$-th pull of arm $i$ yields $X_{i,s}$. For $s \ge 1$ let
$\hat X_{i,s} = \frac{1}{s} \sum_{u=1}^{s} X_{i,u}$ be the mean of the first $s$ rewards of arm $i$, and let

$$
B_{i,s} = \hat X_{i,s} + \sqrt{\frac{a}{s}} \quad \text{for } s \ge 1, \qquad B_{i,0} = +\infty.
$$

For $0 \le t \le n$ let $T_i(t)$ be the number of rounds among $1, \dots, t$ in which arm $i$ is pulled. UCB-E with
exploration parameter $a$ pulls, in each round $t = 1, \dots, n$, an arm $I_t$ maximizing $B_{i, T_i(t-1)}$ over
$i \in \{1, \dots, K\}$, and after round $n$ recommends an arm $J_n$ maximizing $\hat X_{i, T_i(n)}$ over
$i \in \{1, \dots, K\}$. An arm not yet pulled has the bound $+\infty$, so the first $K$ rounds pull every arm once, and
$T_i(n) \ge 1$ for every arm $i$. The source fixes no rule among tied arms.

## Depends on

- [Reward-stack model of a stochastic bandit](../multi-armed-bandits/reward-stack-model-of-a-stochastic-bandit.md)
- [History of a bandit interaction](../multi-armed-bandits/canonical-bandit-model/history.md)
- [Policy for a stochastic bandit](../multi-armed-bandits/canonical-bandit-model/policy.md)
- [Pull count of an arm](../multi-armed-bandits/canonical-bandit-model/pull-count.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

None. This page is a definition.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, "Best arm identification in multi-armed bandits", in *COLT 2010, the 23rd Conference on Learning Theory*, Haifa, 2010; the version read is the authors' copy, whose pages are used here, <http://sbubeck.com/COLT10_ABM.pdf>: Section 2, the arms, the rewards in $[0, 1]$, the pull counts $T_i(t)$ and the empirical means $\hat X_{i,s}$ (p. 2), and Section 3, Figure 2, UCB-E with its parameter $a > 0$ (p. 4). The source defines the algorithm for any reward laws on $[0, 1]$ (p. 2). Its recommendation uses the empirical mean of every arm, which needs each arm to have been pulled; the page takes $n \ge K$, as Theorem 1 of the source does through its condition $0 < a \le \frac{25}{36} \frac{n - K}{H_1}$ (p. 4).
