# Mixed moment growth implies mixed sub-exponential tails

Let $Y$ be a real function on a probability space (no separate measurability assumption is needed, as the finite $L^{p_0}$ bound already implies a.e. strong measurability), let $a, b \ge 0$ and $p_0 \ge 1$, and suppose that $\|Y\|_p \le a\,p + b\sqrt{p}$ for every real $p \ge p_0$. Then for every $\delta > 0$, with $p_\delta = \max\{p_0, \log(e/\delta)\}$ and $t = e\big(a\,p_\delta + b\sqrt{p_\delta}\big)$,

$$
\Pr\big[\,|Y| > t\,\big] \le \delta \qquad\text{and}\qquad \Pr\big[\,|Y| \le t\,\big] \ge 1 - \delta ,
$$

that is, $|Y| \le e(a\,p_\delta + b\sqrt{p_\delta})$ with probability at least $1 - \delta$. The case $p_0 = 2$ has $p_\delta = \max\{2, \log(e/\delta)\}$, and the case $p_0 = 1$, in which the moment bound holds for every $p \ge 1$, has $p_\delta = \max\{1, \log(e/\delta)\}$ (which equals $\log(e/\delta)$ when $\delta \le 1$).

## Proof sketch

Take $p = p_\delta \ge p_0$. If $\|Y\|_p = 0$ then $Y = 0$ almost surely and the event has probability $0$. Otherwise Markov's inequality applied to $|Y|^p$ gives $\Pr[|Y| > e\|Y\|_p] \le e^{-p}$, and the threshold satisfies $e(a p + b\sqrt{p}) \ge e\|Y\|_p$, so the probability is at most $e^{-p_\delta} \le e^{-\log(e/\delta)} = \delta/e \le \delta$. The strict inequality matters: for $Y = 0$ and $a = b = 0$ the event $|Y| \ge 0$ has probability $1$.

## Sources

- O. Bousquet, Y. Klochkov, N. Zhivotovskiy, "Sharper Bounds for Uniformly Stable Algorithms", COLT (2020), arXiv:1910.07833.

The source takes $\delta \in (0, 1)$; the version for all $\delta > 0$ (and without an explicit measurability assumption on $Y$) is derived here.
