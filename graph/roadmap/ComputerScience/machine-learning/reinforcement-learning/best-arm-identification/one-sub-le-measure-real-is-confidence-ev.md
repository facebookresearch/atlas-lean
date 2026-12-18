# The confidence event of successive elimination has probability at least $1 - \delta$

Let $\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed bandit,
with arms $0, \dots, k - 1$, whose rewards lie in $[0, 1]$: for every arm $i$, $P_i$-almost every
reward lies in $[0, 1]$. Let $\mu_i$ be the mean of arm $i$ and
let $\delta > 0$. Let the reward stacks $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be
independent, with $x_{m,i}$ of law $P_i$. Then, with probability at least
$1 - \delta$, for every $s \ge 1$ and every arm $i$,

$$\left| \frac{1}{s} \sum_{m=1}^{s} x_{m,i} - \mu_i \right| < \alpha_s,$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius and
$\log$ is the real logarithm: the confidence event has probability at least
$1 - \delta$. The statement includes every $k$ and every $\delta > 0$: for $k = 0$ there is no
arm and the event holds at every stack, and for $\delta \ge 1$ the bound says nothing, as
$1 - \delta \le 0$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §2.1, p. 1082; §2.3, Lemma 4, p. 1084; §3.1, Algorithm 3, p. 1086, and the proof of Theorem 8, p. 1087. The source uses confidence bands for surviving arms to conclude that the best arm is retained with probability at least $1-\delta$. Here the event at that confidence level gives strict bounds simultaneously for every arm and all its positive sample sizes, with $c=5$. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
