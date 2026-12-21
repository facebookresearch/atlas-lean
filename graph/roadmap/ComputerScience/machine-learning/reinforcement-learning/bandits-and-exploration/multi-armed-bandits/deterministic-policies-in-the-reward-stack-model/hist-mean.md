# Empirical means read off a history

Let $k$ and $t$ be natural numbers, let $h$ be a
history of $t$ rounds of a $k$-armed bandit, let $i$ be an arm and let $s \ge 0$. For $m \ge 0$
let $r_m(i, h)$ be the reward of the $(m + 1)$-th round of $h$ in which arm $i$ is played, and
$0$ if there is none (`nthReward`). The value is

$$\hat\mu_{i,s}(h) = \frac{1}{s} \sum_{m=0}^{s-1} r_m(i, h)$$

for $s \ge 1$, and $0$ for $s = 0$.

In Lean, $r_m(i, h)$ is `nthReward i h m` and the value is
`(∑ m ∈ range s, nthReward i h m) / s`, the division by `0` giving `0`.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, Section 3.1, Algorithm 3, p. 1086 (writes $\hat p^t_a$ for the average reward of arm $a$ by time $t$, when every arm still in play has been sampled $t$ times); the source does not define the value for a missing reward or for $s = 0$. The publisher's copy, the version read: <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
