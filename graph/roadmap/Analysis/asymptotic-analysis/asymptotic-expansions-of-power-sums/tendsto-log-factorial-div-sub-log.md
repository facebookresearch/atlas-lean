# $\log n!$ is $n \log n - n + o(n)$

For natural numbers $n$,
$\log n! / n - \log n \to -1$ as $n \to \infty$; equivalently
$\frac{1}{n} \sum_{k=1}^{n} \log (k/n) \to -1$, the integral of $\log$ over $(0, 1]$.

## Sources

- derived here, from the bounds $n \log n - n - \log n + 1 \le \log n! \le n \log n - n + \log n + 1$ ($n \ge 1$) of Mathlib's `Real.le_sum_log` and `Real.sum_log_le`.
