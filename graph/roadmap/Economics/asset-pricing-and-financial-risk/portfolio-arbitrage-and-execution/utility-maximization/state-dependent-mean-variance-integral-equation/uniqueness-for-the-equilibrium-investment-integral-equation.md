# Uniqueness for the integral equation of equilibrium mean–variance investment

Let $r \in \mathbb R$, $\sigma > 0$, $\beta > 0$, $\gamma > 0$ and $T > 0$. The integral equation

$$c(t) = \frac{\beta}{\gamma \sigma^2} \Bigl\{ e^{-\int_t^T [r + \beta c(s) + \sigma^2 c(s)^2]\,ds} + \gamma\, e^{-\int_t^T \sigma^2 c(s)^2\,ds} - \gamma \Bigr\}, \qquad t \in [0, T],$$

has at most one solution $c$ among the continuous functions $[0, T] \to \mathbb R$.

This page states the uniqueness part of the source's Theorem 4.2. The existence part of that theorem is not stated here. The source prints the second exponent of its equation (13) as $\int_t^T \sigma^2(s) c^2(s)\,ds$; its model has a constant volatility $\sigma$, and its iteration (17) uses $\sigma^2 c^2$, as here.

## Expansion

Proof prerequisites:

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- T. Björk, A. Murgoci and X. Y. Zhou, "Mean–variance portfolio optimization with state-dependent risk aversion", *Mathematical Finance* 24(1):1–24, 2014, <https://doi.org/10.1111/j.1467-9965.2011.00515.x>: Section 2.1 (the model, constant $\alpha, \sigma, r$), Section 4.4: equation (13), the standing assumptions $\beta = \alpha - r > 0$ and $\gamma > 0$ stated before Theorem 4.2, Theorem 4.2 and the uniqueness paragraph of its proof (local Lipschitz continuity of the exponential on bounded sets and the Gronwall inequality).
