# Arms surviving the phases of successive elimination

Let $k \in \mathbb{N}$, and for each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i) \in \mathbb{R}$ and
$r_t \in \mathbb{R}$. The surviving sets $S_t$ are given by $S_0 = \{0, \dots, k - 1\}$ and, for
every $t \in \mathbb{N}$,

$$S_{t+1} = \{ i \in S_t : q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1} \text{ for all } j \in S_t \}.$$

The values $q_0$ and $r_0$ are not used, and the sets are defined for every $t$, also once at most
one arm remains. In successive elimination, $q_t(i)$ is the empirical mean of arm $i$ after $t$
samples and $r_t$ a confidence radius: phase $t$ samples every arm of $S_t$ once more and keeps the
arms of $S_{t+1}$.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1 (pp. 1085–1087), Algorithm 3 (p. 1086). The source states the rule for $n$ arms, the empirical means $\hat p^t_a$ and the radii $\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$, for a constant $c$ and a confidence parameter $\delta > 0$: after each arm of the surviving set $S$ is sampled once more, every arm $a \in S$ with $\hat p^t_{\max} - \hat p^t_a \ge 2 \alpha_t$ is removed, where $\hat p^t_{\max}$ is the largest $\hat p^t_a$ over $a \in S$, and the algorithm stops once one arm remains. The source does not consider other estimates or radii; here the sets are defined for arbitrary real $q_t(i)$ and $r_t$ and for every $t$, also after the source's algorithm stops.
