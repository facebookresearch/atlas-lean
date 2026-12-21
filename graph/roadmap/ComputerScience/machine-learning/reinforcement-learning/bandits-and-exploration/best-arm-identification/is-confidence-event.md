# Confidence event of successive elimination

Let $\nu = (P_0, \dots, P_{k-1})$ be a
stochastic $k$-armed bandit, with arms $0, \dots, k - 1$ and means
$\mu_0, \dots, \mu_{k-1}$, let $\delta$ be a real number, and
let $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be real reward stacks, $x_{m,i}$ being the $m$-th
reward of arm $i$. The confidence event holds at these stacks when, for every $s \ge 1$ and every
arm $i$,

$$\left| \frac{1}{s} \sum_{m=1}^{s} x_{m,i} - \mu_i \right| < \alpha_s,$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius. For
$k = 0$ the event holds at every stack. The first stored observation is labelled $m=1$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §3.1, proof of Theorem 8, p. 1087. The source describes non-strict confidence bands on the surviving arms. This event uses strict bands at every positive stack prefix of every arm. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
