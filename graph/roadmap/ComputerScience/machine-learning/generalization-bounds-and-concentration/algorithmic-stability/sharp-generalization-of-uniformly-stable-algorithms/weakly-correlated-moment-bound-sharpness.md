# The weakly correlated moment bound is sharp up to a logarithm

There are absolute constants $\kappa > 0$ and $c > 0$ such that for every $n \in \mathbb{N}$ and all real $M, \beta \ge 0$ there exist independent fair Rademacher signs $Z = (Z_1, \dots, Z_n)$, that is, $Z$ has the product law of $n$ fair distributions on $\{-1, 1\}$, and measurable functions $g_1, \dots, g_n : \{-1, 1\}^n \to \mathbb{R}$, integrable under that law, such that:

1. for every $i$, $|\mathbb{E}[g_i(Z) \mid Z_i]| \le M$ almost surely;
2. for every $i$, $\mathbb{E}[g_i(Z) \mid (Z_j)_{j \ne i}] = 0$ almost surely;
3. for all $i \ne j$, every $x \in \{-1, 1\}^n$ and every $y \in \{-1, 1\}$, $|g_i(x[j \mapsto y]) - g_i(x)| \le \beta$, where $x[j \mapsto y]$ is $x$ with its $j$-th coordinate replaced by $y$;

and for every real $p$ with $\kappa \le p \le n$,

$$
c \big( p n \beta + M\sqrt{p n} \big) \le \Big\| \sum_{i=1}^n g_i(Z) \Big\|_p ,
$$

where $\|Y\|_p = (\mathbb{E}|Y|^p)^{1/p}$ under that product law.

## Proof sketch

Following Appendix B of the source, take $g_i(Z) = M Z_i + \frac{\beta}{2} Z_i \sum_{j \ne i} Z_j$. Then $\mathbb{E}[g_i \mid Z_{[n]\setminus\{i\}}] = 0$, $\mathbb{E}[g_i \mid Z_i] = M Z_i$ (so $|\mathbb{E}[g_i \mid Z_i]| = M$), and $g_i$ has bounded differences $\beta$ in every coordinate other than the $i$-th. With $S = \sum_i Z_i$, $\sum_i g_i = M S + \frac{\beta}{2} S^2 - \frac{\beta}{2} n$, so by the triangle inequality $\|\sum_i g_i\|_p \ge \|M S + \frac{\beta}{2}S^2\|_p - \frac{\beta}{2}n$. Restricting to $S_+ = S\,\mathbf{1}[S \ge 0]$ and applying Chebyshev's association inequality gives $\|M S_+ + \frac{\beta}{2}S_+^2\|_p \ge \|S_+\|_p \big(M \vee \frac{\beta}{2}\|S_+\|_p\big)$. Hitczenko's moment estimate for weighted Rademacher sums gives $\|S_+\|_p \ge \frac12\|S\|_p \gtrsim \sqrt{pn}$ for $p \le n$, so $\|\sum_i g_i\|_p \ge c'\sqrt{pn}\big(M + \frac{c'\beta}{2}\sqrt{pn}\big) - \frac{\beta}{2}n$ for an absolute $c' > 0$, which is $\gtrsim pn\beta + M\sqrt{pn}$ once $p \ge \kappa$ for a suitable absolute constant $\kappa$.

## Depends on

No page: the statement is self-contained.

## Sources

- O. Bousquet, Y. Klochkov, N. Zhivotovskiy, "Sharper Bounds for Uniformly Stable Algorithms", COLT (2020), arXiv:1910.07833, Proposition 9, with its proof in Appendix B.
