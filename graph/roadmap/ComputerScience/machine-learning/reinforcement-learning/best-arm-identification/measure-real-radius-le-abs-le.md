# Deviation bound for one arm in successive elimination

Let
$\nu = (P_0, \dots, P_{k-1})$ be a stochastic $k$-armed bandit whose
rewards lie in $[0, 1]$: for every arm $i$, $P_i$-almost every reward lies in $[0, 1]$. Let $\mu_i$
be the mean of arm $i$, let $0 < \delta < 1$ and $s \ge 1$, and
let the reward stacks $(x_{m,i})_{m \ge 1,\, 0 \le i \le k - 1}$ be independent, with $x_{m,i}$
of law $P_i$. For an arm $i$, let
$\bar x_{s,i} = \frac{1}{s} \sum_{m=1}^{s} x_{m,i}$ be the mean of its first $s$ rewards. Then

$$\Pr\left[ |\bar x_{s,i} - \mu_i| \ge \alpha_s \right] \le \frac{2 \delta}{5 k s^2},$$

where $\alpha_s = \sqrt{\log(5 k s^2 / \delta) / s}$ is the confidence radius and
$\log$ is the real logarithm.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105, §2.1, p. 1082; §2.3, Lemma 4, p. 1084; §3.1, proof of Theorem 8, p. 1087. The source uses the same deviation threshold for a surviving arm, with a constant $c>4$. Here $c=5$ and $s$ is a deterministic sample size from one reward stack. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
