# Robbins-Monro stochastic approximation and the Robbins-Siegmund theorem

Stochastic approximation with step sizes whose sum diverges and whose squares sum finitely finds the root of a continuous regression function with the right sign pattern from noisy evaluations, almost surely.

**Theorem (Robbins–Monro, with the Robbins–Siegmund lemma).** Let $M : \mathbb{R} \to \mathbb{R}$ be a continuous regression function and $\alpha \in \mathbb{R}$ a level such that $M(\theta^*) = \alpha$ and $(x - \theta^*)(M(x) - \alpha) > 0$ for all $x \ne \theta^*$, with $|M(x) - \alpha| \le C(1 + |x - \theta^*|)$. Let $(a_n)_{n \ge 1}$ be positive step sizes with

$$
\sum_{n=1}^{\infty} a_n = \infty, \qquad \sum_{n=1}^{\infty} a_n^2 < \infty,
$$

and define $x_{n+1} = x_n - a_n (Y_n - \alpha)$, where conditionally on the past $\mathcal{F}_n = \sigma(x_1, Y_1, \dots, Y_{n-1})$ the observation $Y_n$ has mean $M(x_n)$ and variance at most $\sigma^2 < \infty$, and $\mathbb{E} x_1^2 < \infty$. Then $x_n \to \theta^*$ almost surely, and $\sup_n \mathbb{E}(x_n - \theta^*)^2 < \infty$.

The conclusion uses only that the drift is bounded away from zero on every annulus: by continuity, $\inf\{ (x - \theta^*)(M(x) - \alpha) : \delta \le |x - \theta^*| \le 1/\delta \} > 0$ for every $\delta \in (0, 1)$, and this uniform condition may replace continuity. Without it the statement fails: for $\theta^* = 0$, $\alpha = 0$, $M(x) = x$ for $x \le 1$ and $M(x) = x - 1$ for $x > 1$, the sign condition holds but the drift vanishes as $x \downarrow 1$, and without noise, from $x_1 > 1$ and with $a_n = 1/(n+1)$, the iterates tend to $1$ and not to $\theta^* = 0$.

The almost-sure statement rests on the **Robbins–Siegmund theorem**: if nonnegative adapted random variables $V_n, \beta_n, \xi_n, \zeta_n$ satisfy $\mathbb{E}[V_{n+1} \mid \mathcal{F}_n] \le (1 + \beta_n) V_n + \xi_n - \zeta_n$ with $\sum_n \beta_n < \infty$ and $\sum_n \xi_n < \infty$ almost surely, then $V_n$ converges almost surely to a finite limit and $\sum_n \zeta_n < \infty$ almost surely.

## Expansion

Apply the Robbins–Siegmund theorem to $V_n = (x_n - \theta^*)^2$, with $\beta_n$ and $\xi_n$ of order $a_n^2$ from the linear growth and variance bounds and $\zeta_n = 2 a_n (x_n - \theta^*)(M(x_n) - \alpha)$. If the almost-sure limit of $V_n$ were positive, the iterates would eventually stay in an annulus around $\theta^*$, where the drift is bounded below by a positive constant, and $\sum a_n = \infty$ would contradict $\sum \zeta_n < \infty$. The bound on second moments follows by taking expectations in the same inequality. Pages needed: the Robbins–Siegmund almost-supermartingale theorem, the one-step conditional expectation inequality, the uniform drift on annuli from continuity, and the contradiction argument.

## Depends on

- [Asynchronous stochastic approximation: convergence by box shrinking](../../../reinforcement-learning/stochastic-approximation-and-q-learning/temporal-difference-learning/asynchronous-stochastic-approximation-convergence-by-box-shr.md)

## Proof depends on

- [Asynchronous stochastic approximation: convergence by box shrinking](../../../reinforcement-learning/stochastic-approximation-and-q-learning/temporal-difference-learning/asynchronous-stochastic-approximation-convergence-by-box-shr.md)

## Sources

- H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical Statistics 22(3), 400-407, 1951, main convergence theorem. <https://doi.org/10.1214/aoms/1177729586>
- H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and some applications*, Optimizing Methods in Statistics (J. S. Rustagi, ed.), Academic Press, 233-257, 1971, Theorem 1. <https://doi.org/10.1016/B978-0-12-604550-5.50015-8>
