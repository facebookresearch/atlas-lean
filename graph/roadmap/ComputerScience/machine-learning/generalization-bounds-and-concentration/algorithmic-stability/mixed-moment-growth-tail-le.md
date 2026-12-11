# Mixed moment growth implies mixed sub-exponential tails

If the $L^p$ norm of a real random
variable $Y$ is at most $a p + b \sqrt{p}$ for every real $p \ge p_0$, where $a, b \ge 0$ and
$p_0 \ge 1$, then for every $0 < \delta < 1$ the strict upper tail of the absolute value of $Y$ at
$e \, (a p_\delta + b \sqrt{p_\delta})$, with $p_\delta = \max(p_0, \log(e / \delta))$, has
probability at most $\delta$; the complementary event has probability at least $1 - \delta$.

The random variable is assumed almost everywhere strongly measurable.

## Sources

- O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable Algorithms*, COLT (2020), §2.2, Lemma 1 (moment-to-tail direction), https://arxiv.org/abs/1910.07833. The lemma states the case $p_0 = 1$, where $p_\delta = \log(e/\delta)$, with the constants $a$ and $b$ swapped: it writes the moment bound $\sqrt{p}\,a + pb$. The arbitrary-cutoff form adapts the Markov argument in Appendix A.
