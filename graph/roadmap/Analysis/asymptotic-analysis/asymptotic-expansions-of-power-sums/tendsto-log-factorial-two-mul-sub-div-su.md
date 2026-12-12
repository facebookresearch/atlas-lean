# The average of $\log (1 + k/n)$ tends to $2 \log 2 - 1$

For natural numbers $n$,
$(\log (2n)! - \log n!) / n - \log n \to 2 \log 2 - 1$ as $n \to \infty$; equivalently
$\frac{1}{n} \sum_{k=1}^{n} \log (1 + k/n) \to 2 \log 2 - 1$, the integral of $\log$ over
$[1, 2]$.

## Sources

- derived here from `tendsto_log_factorial_div_sub_log`, since for $n \ge 1$ the expression is $2 f(2n) - f(n) + 2 \log 2$ with $f(m) = \log m! / m - \log m$.
