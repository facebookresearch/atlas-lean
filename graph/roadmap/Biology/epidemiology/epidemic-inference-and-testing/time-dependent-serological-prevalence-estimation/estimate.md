# Estimate

For lag-dependent bin probabilities $r(k)$ and observed daily frequencies $y(T)$, the
unclipped incidence estimate $g(n)$ on day $n\ge 0$ is defined by

$$
g(n)=\frac{y(n+1)-r(0)}{r(1)-r(0)}-
\sum_{t=0}^{n-1} g(t)\frac{r(n+1-t)-r(0)}{r(1)-r(0)}.
$$

The sum is empty at $n=0$. Division by zero gives zero; statistical use requires
$r(1)\ne r(0)$.
