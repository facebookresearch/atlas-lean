# Gaussian process bandit optimization: GP-UCB regret via information gain

Srinivas, Krause, Kakade and Seeger bounded the cumulative regret of the GP-UCB algorithm for optimizing an unknown function by the square root of T times the maximal information gain of the Gaussian-process kernel.

**Theorem (Srinivas–Krause–Kakade–Seeger, 2012).** Let $D$ be a finite nonempty set, $k : D \times D \to \mathbb{R}$ a positive semidefinite kernel with $k(x, x) \le 1$, and $f \sim \mathrm{GP}(0, k)$. In round $t = 1, \ldots, T$ the learner picks $x_t \in D$ (points may be repeated) and observes $y_t = f(x_t) + \epsilon_t$ with independent $\epsilon_t \sim N(0, \sigma^2)$, $\sigma > 0$. Define the maximal information gain

$$
\gamma_T = \max_{x_1, \ldots, x_T \in D}\ \frac12\ln\det\bigl(I_T + \sigma^{-2}K_T\bigr), \qquad K_T = [k(x_i, x_j)]_{i,j \le T},
$$

the maximum over sequences (multisets) of $T$ points, which equals the maximal mutual information between $f$ and $T$ noisy observations. GP-UCB chooses $x_t \in \arg\max_x \mu_{t-1}(x) + \beta_t^{1/2}\sigma_{t-1}(x)$, with posterior mean $\mu_{t-1}$ and standard deviation $\sigma_{t-1}$, and $\beta_t = 2\ln(|D|t^2\pi^2/(6\delta))$. Then with probability at least $1 - \delta$, for all $T \ge 1$,

$$
\sum_{t=1}^T\bigl(f(x^*) - f(x_t)\bigr) \le \sqrt{C_1 T\beta_T\gamma_T}, \qquad C_1 = \frac{8}{\ln(1 + \sigma^{-2})}, \quad x^* \in \arg\max_D f .
$$

Analogous bounds hold for compact $D \subset [0, r]^d$ under smoothness assumptions on $k$, and for $f$ of bounded norm in the reproducing kernel Hilbert space of $k$ with bounded sub-Gaussian noise, with modified $\beta_t$.

## Expansion

A union bound over $D$ and $t$ with Gaussian tails gives $|f(x) - \mu_{t-1}(x)| \le \beta_t^{1/2}\sigma_{t-1}(x)$ for all $x, t$ with probability $1 - \delta$. On this event the instantaneous regret is at most $2\beta_t^{1/2}\sigma_{t-1}(x_t)$. For the adaptively chosen sequence, the conditional mutual information identity for Gaussian observations gives $\frac12\sum_t\ln(1 + \sigma^{-2}\sigma_{t-1}^2(x_t)) = \frac12\ln\det(I + \sigma^{-2}K_T) \le \gamma_T$, and, since $\sigma^{-2}\sigma_{t-1}^2(x_t) \in [0, \sigma^{-2}]$ (using $k \le 1$), the inequality $u \le \frac{\sigma^{-2}}{\ln(1 + \sigma^{-2})}\ln(1 + u)$ for $u \in [0, \sigma^{-2}]$ together with Cauchy–Schwarz gives the bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Gaussian-process posterior mean and variance updates.
- Information gain of noisy observations and its log-determinant form for adaptively chosen points.
- Union bounds with Gaussian tails over a finite domain and all rounds.

## Depends on

- [The Gaussian-process posterior](../../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)

## Proof depends on

- [The Gaussian-process posterior](../../../supervised-learning/gaussian-process-regression/cond-distrib-test-given-targets.md)
- [Stochastic linear bandit](stochastic-linear-bandit.md)

## Sources

- N. Srinivas, A. Krause, S. M. Kakade and M. W. Seeger, "Information-theoretic regret bounds for Gaussian process optimization in the bandit setting", IEEE Transactions on Information Theory 58(5) (2012), 3250–3265, [doi:10.1109/TIT.2011.2182033](https://doi.org/10.1109/TIT.2011.2182033) (regret theorem for finite domains and its extensions).
