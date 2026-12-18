# Saddle-node bifurcation normal form

Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of $(0, 0)$ and let $f \in C^2(U, \mathbb{R})$ satisfy $f(0, 0) = 0$, $f_x(0, 0) = 0$, $f_\mu(0, 0) \ne 0$, and $f_{xx}(0, 0) \ne 0$. Near $(0, 0)$, the equilibria of $\dot{x} = f(x, \mu)$ form a smooth fold producing two opposite-stability equilibria on one side of $\mu = 0$ and none on the other.

## Statement

Under the hypotheses above, there exist $\delta > 0$, $\varepsilon > 0$, and a unique function $\varphi \in C^2((-\delta, \delta), (-\varepsilon, \varepsilon))$ satisfying

$$
\varphi(0) = 0, \qquad \varphi'(0) = 0, \qquad \varphi''(0) = -\frac{f_{xx}(0, 0)}{f_\mu(0, 0)} \ne 0,
$$

such that for all $(x, \mu) \in (-\delta, \delta) \times (-\varepsilon, \varepsilon)$, we have $f(x, \mu) = 0$ if and only if $\mu = \varphi(x)$. Define the fold orientation sign

$$
\sigma = -\operatorname{sgn}\!\left(\frac{f_{xx}(0, 0)}{f_\mu(0, 0)}\right) \in \{-1, +1\}.
$$

Restricting $\delta$ if necessary, there is $\varepsilon_1\in(0,\varepsilon]$ such that, for $|\mu|<\varepsilon_1$:

1. For $\sigma \mu < 0$, the equation $f(x, \mu) = 0$ has no solution in $(-\delta, \delta)$.
2. For $\mu = 0$, the unique equilibrium in $(-\delta, \delta)$ is $x = 0$, which is semistable (attracting on one side and repelling on the other).
3. For $\sigma \mu > 0$, there are exactly two equilibria $x_-(\mu) < 0 < x_+(\mu)$ in $(-\delta, \delta)$, both hyperbolic, with

    $$
    \operatorname{sgn}\bigl(f_x(x, \varphi(x))\bigr) = \operatorname{sgn}\bigl(x\, f_{xx}(0, 0)\bigr) \qquad (0 < |x| < \delta),
    $$

    so one equilibrium is locally asymptotically stable ($f_x < 0$) and the other is unstable ($f_x > 0$).

## Proof idea

Since $f(0, 0) = 0$ and $f_\mu(0, 0) \ne 0$, the implicit function theorem solves $f(x, \mu) = 0$ uniquely as $\mu = \varphi(x)$ on a small rectangle $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$. Differentiating $f(x, \varphi(x)) = 0$ twice gives $\varphi'(0) = 0$ and $\varphi''(0) = -f_{xx}(0, 0) / f_\mu(0, 0) \ne 0$, so $\varphi$ has a strict local extremum at $x = 0$. Expanding $f_x(x, \varphi(x)) = f_{xx}(0, 0) x + o(x)$ determines the sign of the linearization on each branch, and the scalar sign criteria yield stability and instability.

## Depends on

- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)

## Proof depends on

- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)
- [Stability from the sign of `F` on both sides of a zero](../stability-of-equilibria/is-lyapunov-stable-of-pos-of-neg.md)
- [Instability from the sign of `F` below a zero](../stability-of-equilibria/not-is-lyapunov-stable-of-neg.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4, Theorem 3.4.1 (Sotomayor's saddle-node criterion, pp. 148–150).
- Yu. A. Kuznetsov, [*Elements of Applied Bifurcation Theory*](https://doi.org/10.1007/978-1-4757-3978-7), 3rd ed., Springer, 2004, Chapter 3 (topological normal form of the fold bifurcation).
