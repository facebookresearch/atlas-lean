# Uniqueness for the integral equation of equilibrium mean–variance investment

Let $r \in \mathbb R$, $\sigma > 0$, $\beta > 0$, $\gamma > 0$ and $T > 0$. The integral equation

$$c(t) = \frac{\beta}{\gamma \sigma^2} \Bigl\{ e^{-\int_t^T [r + \beta c(s) + \sigma^2 c(s)^2]\,ds} + \gamma\, e^{-\int_t^T \sigma^2 c(s)^2\,ds} - \gamma \Bigr\}, \qquad t \in [0, T],$$

has at most one solution $c$ among the continuous functions $[0, T] \to \mathbb R$.

This page states the uniqueness part of the source's Theorem 4.2. The existence part of that theorem is not stated here. The source prints the second exponent of its equation (13) as $\int_t^T \sigma^2(s) c^2(s)\,ds$; its model has a constant volatility $\sigma$, and its iteration (17) uses $\sigma^2 c^2$, as here.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Proof

Let $c_1, c_2$ be continuous solutions. They are bounded: $|c_i| \le M$ on $[0, T]$ for some $M$. Write $\varphi(v) = r + \beta v + \sigma^2 v^2$ and $\psi(v) = \sigma^2 v^2$, and $E_i(t) = \int_t^T \varphi(c_i(s))\,ds$, $F_i(t) = \int_t^T \psi(c_i(s))\,ds$.

1. *Lipschitz bounds.* By the mean value theorem, $|\varphi(v) - \varphi(w)| \le (\beta + 2\sigma^2 M)|v - w|$ and $|\psi(v) - \psi(w)| \le 2\sigma^2 M |v - w|$ for $v, w \in [-M, M]$. With $A = T \max_{|v| \le M} |\varphi(v)|$ and $B = T\sigma^2 M^2$, the exponents satisfy $|E_i(t)| \le A$ and $0 \le F_i(t) \le B$. By the mean value theorem again, $|e^{-x} - e^{-y}| \le e^{A}|x - y|$ for $x, y \in [-A, A]$.
2. *Integral inequality.* Subtracting the equations for $c_1$ and $c_2$,

    $$|c_1(t) - c_2(t)| \le \frac{\beta}{\gamma\sigma^2}\Bigl(e^{A}|E_1(t) - E_2(t)| + \gamma e^{B}|F_1(t) - F_2(t)|\Bigr) \le K \int_t^T |c_1(s) - c_2(s)|\,ds,$$

    with

    $$K = \frac{\beta}{\gamma\sigma^2}\bigl(e^{A}(\beta + 2\sigma^2 M) + 2\gamma e^{B}\sigma^2 M\bigr).$$

3. *Gronwall.* The function $u(\tau) = |c_1(T - \tau) - c_2(T - \tau)|$ is continuous and nonnegative on $[0, T]$. Substituting $s = T - v$ in step 2 gives $u(\tau) \le 0 + K\int_0^\tau u(v)\,dv$ for $\tau \in [0, T]$. The Gronwall inequality with $a = 0$ gives $u \equiv 0$, so $c_1 = c_2$.

## Sources

- T. Björk, A. Murgoci and X. Y. Zhou, "Mean–variance portfolio optimization with state-dependent risk aversion", *Mathematical Finance* 24(1):1–24, 2014, <https://doi.org/10.1111/j.1467-9965.2011.00515.x>: Section 2.1 (the model, constant $\alpha, \sigma, r$), Section 4.4: equation (13), the standing assumptions $\beta = \alpha - r > 0$ and $\gamma > 0$ stated before Theorem 4.2, Theorem 4.2 and the uniqueness paragraph of its proof (local Lipschitz continuity of the exponential on bounded sets and the Gronwall inequality).
