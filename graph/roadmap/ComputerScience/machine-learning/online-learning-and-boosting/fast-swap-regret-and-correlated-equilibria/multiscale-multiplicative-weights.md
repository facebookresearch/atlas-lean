# Multi-scale multiplicative weights for swap regret

Fix $n \ge 2$ actions, a target $\varepsilon \in (0,1]$ and a reward width $B > 0$ (for $n = 1$ swap regret is identically zero). The number of levels is $S = \lceil \log_2(1/\varepsilon) \rceil + 1$, the [block size](block-size.md) is $H = \lceil 4\log(n)\,2^{2S} \rceil$, and the algorithm runs for the [horizon](horizon.md) $T = H^{2^S}$ days, with daily rewards $r_t \in [0, B]^n$ and losses $\ell_t = B - r_t$.

The **multi-scale multiplicative [weights](../hedge-algorithm/weights.md)** algorithm maintains $2^S$ threads. Thread $k \in \{1, \dots, 2^S\}$ restarts every $H^k$ days, $T/H^k$ times in total; during each run it groups $H^{k-1}$ consecutive days into one meta-day, and on each day it plays the normalized [Hedge](../hedge-algorithm/update.md) weights obtained from unit weights by one update per meta-day completed so far in the [current run](run-of.md), at the [rate](rate.md)

$$\eta_k = \frac{\sqrt{\log(n)/H}}{H^{k-1}B},$$

on the [meta-day aggregated losses](meta-loss.md) (the sums of the losses of its $H^{k-1}$ days). Every thread's play is a probability distribution, and on each day the learner plays the uniform mixture of the current distributions of all threads. The block size satisfies

$$4\,\frac{\log n}{\varepsilon^2} \le H \le 66\,\frac{\log n}{\varepsilon^2},$$

so $H = \Theta(\log n/\varepsilon^2)$ with constants independent of $n$ and $\varepsilon$.

## Sources

- B. Peng, A. Rubinstein, "Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria", STOC (2024), arXiv:2310.19647, Algorithm 2, with the learning rate of Lemma 2.4.
