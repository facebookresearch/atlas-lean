# Period-doubling (flip) bifurcation for scalar maps

Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of $(0, 0)$ and let $f \in C^3(U, \mathbb{R})$ satisfy $f(0, 0) = 0$ and $f_x(0, 0) = -1$. Under nonvanishing transversality and cubic flip coefficient $c_0 \ne 0$, a unique branch of minimal period-$2$ orbits bifurcates from the fixed-point branch at $\mu = 0$.

## Statement

Since $f_x(0, 0) = -1 \ne 1$, the implicit function theorem yields a unique $C^3$ fixed-point branch $x^*(\mu)$ near $0$ with $x^*(0) = 0$ and $f(x^*(\mu), \mu) = x^*(\mu)$. Define the multiplier $\lambda(\mu) = f_x(x^*(\mu), \mu)$, so $\lambda(0) = -1$, and assume the transversality and nondegeneracy conditions

$$
\lambda'(0) = f_{x\mu}(0, 0) + \frac{1}{2} f_\mu(0, 0) f_{xx}(0, 0) \ne 0, \qquad c_0 = \frac{1}{2}\bigl(f_{xx}(0, 0)\bigr)^2 + \frac{1}{3} f_{xxx}(0, 0) \ne 0.
$$

Then there exist $\delta, \varepsilon > 0$ such that on $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$, letting $m(\mu) = -1 - \lambda(\mu)$ (so $m(\mu) > 0$ where the fixed point is repelling, $|\lambda(\mu)| > 1$, and $m(\mu) < 0$ where it is attracting, $|\lambda(\mu)| < 1$):

1. For $c_0\, m(\mu) \le 0$, the map $f(\cdot, \mu)$ has no orbit of minimal period $2$ inside $(-\delta, \delta)$.
2. For $c_0\, m(\mu) > 0$, there is a unique orbit $\{p_-(\mu), p_+(\mu)\} \subset (-\delta, \delta)$ of minimal period $2$ with $p_\pm(\mu) = x^*(\mu) \pm \sqrt{2 m(\mu) / c_0} + O(|\mu|)$ and two-step multiplier

    $$
    (f^2)_x\bigl(p_\pm(\mu), \mu\bigr) = 1 - 4\, m(\mu) + o(\mu).
    $$

Consequently, when $c_0 > 0$ (**supercritical flip**), the $2$-cycle exists on the side $m(\mu) > 0$ and is locally asymptotically stable; when $c_0 < 0$ (**subcritical flip**), the $2$-cycle exists on the side $m(\mu) < 0$ and is repelling.

## Proof idea

Shift coordinates to $y = x - x^*(\mu)$ so that $y = 0$ is fixed for all $\mu$, with Taylor expansion $g(y, \mu) = \lambda(\mu) y + a(\mu) y^2 + b(\mu) y^3 + o(y^3)$, where $a(0) = \tfrac{1}{2} f_{xx}(0, 0)$ and $b(0) = \tfrac{1}{6} f_{xxx}(0, 0)$. Composing $g$ with itself gives

$$
g^2(y, \mu) - y = y\Bigl(\bigl(\lambda(\mu)^2 - 1\bigr) - c_0 y^2 + o\bigl(|\mu| + y^2\bigr)\Bigr),
$$

since the $y^2$ coefficient of $g^2(y, 0)$ vanishes and its $y^3$ coefficient is $-(2a(0)^2 + 2b(0)) = -c_0$. Because $\lambda(\mu)^2 - 1 = 2 m(\mu) + O(\mu^2)$ with $m'(0) = -\lambda'(0) \ne 0$, solving the reduced equation via the implicit function theorem produces the bifurcating period-$2$ pair and yields $(g^2)_y(p_\pm, \mu) = 1 - 4 m(\mu) + o(\mu)$. For the logistic map $r x(1 - x)$ at $r = 3$, $x^* = 2/3$, we have $f_{xx} = -6$, $f_{xxx} = 0$, $c_0 = 18 > 0$, recovering its supercritical first period doubling.

## Depends on

None. The theorem is stated for general $C^3$ scalar one-parameter families.

## Proof depends on

- [Fixed points and multipliers of the logistic map](../logistic-map-bifurcation/fixed-points.md)
- [The first period doubling of the logistic map](../logistic-map-bifurcation/first-period-doubling.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.5, Theorem 3.5.1 (flip bifurcation).
- Yu. A. Kuznetsov, [*Elements of Applied Bifurcation Theory*](https://doi.org/10.1007/978-1-4757-3978-7), 3rd ed., Springer, 2004, Chapter 4 (normal form and nondegeneracy coefficient for the flip bifurcation).
