# Beverton–Holt attractor with periodic growth and carrying capacity

Let $p \ge 1$ be an integer. Suppose the real sequences $(\mu_t)$ and $(K_t)$ satisfy $\mu_t > 1$, $K_t > 0$, $\mu_{t+p}=\mu_t$ and $K_{t+p}=K_t$ for every integer $t \ge 0$. The recurrence

$$
x_{t+1} = \frac{\mu_t K_t x_t}{K_t + (\mu_t - 1)x_t}
$$

has exactly one positive $p$-periodic solution $\bar x$. Every solution with $x_0>0$ satisfies $x_t-\bar x_t \to 0$ as $t\to\infty$.

Each value of $\bar x$ is a weighted harmonic mean of the capacities over one period. For integers $0 \le k,j < p$, set

$$
M = \prod_{i=0}^{p-1}\mu_i, \qquad
w_{k,j} = \frac{\mu_{k+j}-1}{M-1}\prod_{i=0}^{j-1}\mu_{k+i},
$$

with the empty product equal to one. For each phase $k$ the weights are positive, and

$$
\sum_{j=0}^{p-1}w_{k,j}=1, \qquad
\frac{1}{\bar x_k} = \sum_{j=0}^{p-1}\frac{w_{k,j}}{K_{k+j}}.
$$

## Depends on

- [Beverton–Holt map](../beverton-holt.md)

## Proof depends on

- [Reciprocal form of the Beverton–Holt recurrence](beverton-holt-reciprocal-recurrence.md)

## Sources

- M. Bohner, J. Mesquita and S. Streipert, [*The Beverton–Hold model on isolated time scales*](https://www.aimspress.com/aimspress-data/mbe/2022/11/PDF/mbe-19-11-544.pdf), Mathematical Biosciences and Engineering 19 (2022), 11693–11716, Theorem 3.1, equations (3.2)–(3.3) and Example 3.5 (pp. 11700–11705), for the positive periodic solution and its global attraction in integer time.
- Y. Yang and R. J. Sacker, [*Resonance and attenuation in the n-periodic Beverton–Holt equation*](https://dornsife.usc.edu/robert-sacker/wp-content/uploads/sites/256/2023/06/Yang-Sacker-BH.pdf), Journal of Difference Equations and Applications 19 (2013), 1174–1191, equation (4) and §3, equations (14) and (25)–(27), for the weights and the formula at each phase.
