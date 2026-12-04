
# The tail exponent of the linear bound exceeds one

In the [income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md), under (A2) and (A3), with $\gamma > 1$, let $\mu = (\beta\, \mathbb E R^{1-\gamma})^{1/\gamma}$. Then $\mu \ge \beta$, and there is a unique $\alpha > 0$ with

$$\mathbb E\bigl[(\mu R)^\alpha\bigr] = 1,$$

and $\alpha > 1$.

## Depends on

- [Income fluctuation problem with capital income risk](income-fluctuation-problem-with-capital-income-risk.md)
- [The tail exponent equation has a unique positive root](../pareto-tails-of-wealth-from-capital-income-risk/the-tail-exponent-equation-has-a-unique-positive-root.md)

## Proof depends on

The proof uses Jensen's and Hölder's inequalities and dominated convergence; it cites no other page.

*$\mu \ge \beta$.* Let $x = \mathbb E R$. Since $r \mapsto r^{1-\gamma}$ is convex, Jensen's inequality gives $\mu^\gamma = \beta\, \mathbb E R^{1 - \gamma} \ge \beta x^{1-\gamma}$. By (A2), $\mu < 1/x$, so $\beta x^{1-\gamma} \le \mu^\gamma < x^{-\gamma}$, that is, $\beta x < 1$. Since $1 - \gamma < 0$, this gives $x^{1-\gamma} > \beta^{\gamma - 1}$, so $\mu^\gamma > \beta^\gamma$.

*Properties of $M = \mu R$.* $M \ge \mu \underline R > 0$. All moments of $M$ are finite by (A3), and so is $\mathbb E|\log M|$, because $|\log M| \le |\log(\mu \underline R)| + M$. Jensen's inequality gives $\mathbb E \log M \le \log \mathbb E M < 0$ by (A2). Finally, $\mathbb P(M > 1) \ge \mathbb P(\beta R > 1) > 0$ by $\mu \ge \beta$ and (A3).

*Conclusion.* The function $s \mapsto \mathbb E M^s$ is finite and convex on $[0, \infty)$, equals $1$ at $0$, has right derivative $\mathbb E \log M < 0$ at $0$, and tends to $\infty$ because $\mathbb P(M > 1) > 0$. So there is a unique $\alpha > 0$ with $\mathbb E M^\alpha = 1$, with $\mathbb E M^s < 1$ for $0 < s < \alpha$ and $\mathbb E M^s > 1$ for $s > \alpha$. Since $\mathbb E M = \mu\, \mathbb E R < 1$, $s = 1$ lies below $\alpha$.

## Sources
- J. Benhabib, A. Bisin and S. Zhu, "The wealth distribution in Bewley economies with capital income risk", *Journal of Economic Theory* 159:489–515, 2015, <https://doi.org/10.1016/j.jet.2015.07.013> (version read: the published article, from the Internet Archive capture of 16 September 2026 of the co-author's former link, <https://shenghaozhu.weebly.com/uploads/2/3/0/5/23050810/benhabibbisinzhu2015.pdf>): Section 4, the bound $a_{t+1} \le \mu R_{t+1} a_t + y_{t+1}$ (p. 496), and the proof of Theorem 4 (pp. 498–500). The proof of the root is written out on this page.
