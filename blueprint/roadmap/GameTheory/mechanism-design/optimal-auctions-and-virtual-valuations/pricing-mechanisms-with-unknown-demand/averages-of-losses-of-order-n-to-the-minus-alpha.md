# Averages of losses of order n to the minus alpha

Let $L_n > 0$ and $a > 0$. If $L_n / n^{-\alpha} \to a$ for some $\alpha \in (0, 1)$, then $\frac{1}{n}\sum_{i=1}^n L_i \big/ L_n \to \frac{1}{1 - \alpha}$; so the per-buyer loss of a sequential pricing mechanism, which on buyer $i$ incurs the loss $L_i$ of pricing from $i - 1$ observations, converges at the same rate as $L_n$. If instead $n L_n \to a$, then $\frac{1}{n}\sum_{i=1}^n L_i \big/ \frac{\log n}{n} \to a$: sequential pricing slows convergence by the factor $\log n$.

## Proof sketch

For $\alpha \in [0, 1)$, $\sum_{i \le n} i^{-\alpha} / \frac{n^{1-\alpha}}{1-\alpha} \to 1$ by comparison with $\int_1^n x^{-\alpha}\,dx$, and $\sum_{i \le n} i^{-1} / \log n \to 1$ likewise. Given $\varepsilon > 0$, take $N$ with $|L_i - a\,i^{-\alpha}| \le \varepsilon\,i^{-\alpha}$ for $i > N$; then $\sum_{i \le n} L_i$ differs from $a \sum_{i \le n} i^{-\alpha}$ by at most $\varepsilon \sum_{i \le n} i^{-\alpha}$ plus a constant, and the sums diverge, so $\sum_{i \le n} L_i / \sum_{i \le n} i^{-\alpha} \to a$. Dividing by $n$ and by $L_n \sim a\,n^{-\alpha}$ gives both claims (the source uses Cesàro's theorem and the integral test).

## Depends on

None.

## Proof depends on

None.

## Sources

- Ilya Segal, "Optimal Pricing Mechanisms with Unknown Demand", American Economic Review 93(3) (2003), 509–529, doi:10.1257/000282803322156963 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/pricing.pdf), Section V.B–C, the rate comparisons for sequential pricing (pp. 524–525).
