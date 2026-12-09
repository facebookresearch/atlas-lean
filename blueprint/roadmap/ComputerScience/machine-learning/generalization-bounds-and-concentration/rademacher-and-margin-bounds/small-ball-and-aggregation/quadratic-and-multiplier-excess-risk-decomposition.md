# Quadratic and multiplier decomposition of squared excess risk

For squared-loss empirical risk minimization over a closed convex class $\mathcal{F}$, the empirical excess risk splits identically into a nonnegative quadratic process $Q_n(f)$ and a linear multiplier process $M_n(f)$, isolating lower-tail isometry from noise correlation.

Let $(\mathcal{X} \times \mathbb{R}, P)$ be a probability space with $(X, Y) \sim P$, let $\mathcal{F} \subseteq L^2(P_X)$ be a closed convex class of predictors, and suppose $Y \in L^2(P)$. Fix a population risk minimizer $f^* \in \mathcal{F}$ satisfying
\[
\mathbb{E}[(f^*(X)-Y)^2] \le \mathbb{E}[(f(X)-Y)^2]
\quad\text{for every }f\in\mathcal{F},
\]
and assume it is unique in $L^2(P_X)$: any member of $\mathcal{F}$ attaining the same risk equals $f^*$ as an $L^2(P_X)$ equivalence class. For sample evaluation, use the fixed measurable representatives supplied by the coercion from $L^2(P_X)$ to functions. Write $\xi = f^*(X) - Y$ for the population residual. The squared loss is $\ell_f(x,y)=(f(x)-y)^2$.

For any $n \ge 1$ and i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n) \sim P$, every $f \in \mathcal{F}$ satisfies the algebraic identity
\[
\frac{1}{n} \sum_{i=1}^n \bigl((f(X_i) - Y_i)^2 - (f^*(X_i) - Y_i)^2\bigr) = Q_n(f) + M_n(f),
\]
where the **quadratic process** and **multiplier process** are
\[
Q_n(f) = \frac{1}{n} \sum_{i=1}^n \bigl(f(X_i) - f^*(X_i)\bigr)^2, \qquad M_n(f) = \frac{2}{n} \sum_{i=1}^n \xi_i \bigl(f(X_i) - f^*(X_i)\bigr).
\]

Realize the sample as measurable maps $(X_i,Y_i):\Omega\to\mathcal{X}\times\mathbb{R}$ on a probability space $(\Omega,\mu)$, independent with respect to $\mu$ and each having pushforward law $P$. The identity and $Q_n(f)\ge 0$ hold for every sample outcome $\omega\in\Omega$.

## Expansion

Statement prerequisites:

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)

Proof prerequisites:

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)

## Sources

- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Section 3, Equation (3.1). <https://doi.org/10.1145/2699439>
