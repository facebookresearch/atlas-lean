# Quadratic and multiplier decomposition of squared excess risk

For squared-loss empirical risk minimization over a closed convex class $\mathcal{F}$, the empirical excess risk splits identically into a nonnegative quadratic process $Q_n(f)$ and a linear multiplier process $M_n(f)$, isolating lower-tail isometry from noise correlation.

Let $(\mathcal{X} \times \mathbb{R}, P)$ be a probability space with $(X, Y) \sim P$, let $\mathcal{F} \subseteq L^2(P_X)$ be a closed convex class of predictors, and suppose $Y \in L^2(P)$ so that the population risk minimizer $f^* = \arg\min_{f \in \mathcal{F}} \mathbb{E}[(f(X) - Y)^2]$ exists and is unique in $L^2(P_X)$. Write $\xi = f^*(X) - Y$ for the population residual.

For any $n \ge 1$ and i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n) \sim P$, every $f \in \mathcal{F}$ satisfies the algebraic identity

$$
\frac{1}{n} \sum_{i=1}^n \bigl((f(X_i) - Y_i)^2 - (f^*(X_i) - Y_i)^2\bigr) = Q_n(f) + M_n(f),
$$

where the **quadratic process** and **multiplier process** are

$$
Q_n(f) = \frac{1}{n} \sum_{i=1}^n \bigl(f(X_i) - f^*(X_i)\bigr)^2, \qquad M_n(f) = \frac{2}{n} \sum_{i=1}^n \xi_i \bigl(f(X_i) - f^*(X_i)\bigr).
$$

By the Hilbert-space projection characterization of $f^*$ on the convex set $\mathcal{F}$, $\mathbb{E}[\xi (f(X) - f^*(X))] \ge 0$ for every $f \in \mathcal{F}$ (so $\mathbb{E}[M_n(f)] \ge 0$, vanishing identically when $f^*$ is the conditional expectation $\mathbb{E}[Y \mid X]$), and $\mathbb{E}[(f(X) - Y)^2] - \mathbb{E}[(f^*(X) - Y)^2] \ge \|f - f^*\|_{L^2(P_X)}^2$.

## Depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)

## Proof depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)

## Sources

- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Section 2. <https://doi.org/10.1145/2699439>
