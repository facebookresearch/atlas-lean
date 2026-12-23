# Reciprocal form of the Beverton–Holt recurrence

For each integer $t \ge 0$, let $\mu_t > 1$ and $K_t > 0$ be real. Start with $x_0 > 0$ and set

$$
x_{t+1} = \frac{\mu_t K_t x_t}{K_t + (\mu_t - 1)x_t}.
$$

All $x_t$ are positive. Put $q_t = 1/\mu_t$. On positive sequences, the Beverton–Holt equation holds if and only if the reciprocals $y_t = 1/x_t$ satisfy the affine recurrence

$$
y_{t+1} = q_t y_t + \frac{1-q_t}{K_t}.
$$

For integers $0 \le s \le t$, put $Q_{s,t} = \prod_{i=s}^{t-1} q_i$, with $Q_{t,t}=1$. The solution between any two such times satisfies

$$
y_t = Q_{s,t} y_s + \sum_{j=s}^{t-1} Q_{j+1,t}\,\frac{1-q_j}{K_j},
$$

where the sum is zero for $s=t$.

## Depends on

- [Beverton–Holt map](../beverton-holt.md)

## Sources

- M. Bohner, J. Mesquita and S. Streipert, [*The Beverton–Hold model on isolated time scales*](https://www.aimspress.com/aimspress-data/mbe/2022/11/PDF/mbe-19-11-544.pdf), Mathematical Biosciences and Engineering 19 (2022), 11693–11716, equations (1.3)–(1.5), Remark 2.3, the product formula on p. 11697, Theorem 2.9 (2.5), and the positivity statement after Theorem 3.1 on p. 11700. Here time advances in unit steps as in Example 3.5, and $\mu_t$ denotes the paper's $\eta(t)$.
