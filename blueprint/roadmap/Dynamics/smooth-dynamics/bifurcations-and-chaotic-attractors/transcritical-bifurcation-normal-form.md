# Transcritical bifurcation normal form

Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of $(0, 0)$ and let $f \in C^2(U, \mathbb{R})$ satisfy $f(0, \mu) = 0$ for all $(0, \mu) \in U$, together with $f_x(0, 0) = 0$, $f_{x\mu}(0, 0) \ne 0$, and $f_{xx}(0, 0) \ne 0$. Then a second equilibrium branch crosses $x = 0$ transversely at $\mu = 0$ and the two branches exchange stability.

## Statement

Under the hypotheses above, there exist $\delta > 0$, $\varepsilon > 0$, and a unique function $x^* \in C^1((-\varepsilon, \varepsilon), (-\delta, \delta))$ satisfying

$$
x^*(0) = 0, \qquad (x^*)'(0) = -\frac{2\, f_{x\mu}(0, 0)}{f_{xx}(0, 0)} \ne 0,
$$

such that the equilibria of $\dot{x} = f(x, \mu)$ in $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$ are precisely $(0, \mu)$ and $(x^*(\mu), \mu)$. Shrinking $\varepsilon > 0$ if necessary, for every nonzero $\mu \in (-\varepsilon, \varepsilon)$ both equilibria are hyperbolic with opposite linearizations:

$$
f_x(0, \mu) = f_{x\mu}(0, 0)\,\mu + o(\mu), \qquad f_x\bigl(x^*(\mu), \mu\bigr) = -f_{x\mu}(0, 0)\,\mu + o(\mu).
$$

Hence the trivial equilibrium $x = 0$ and the nontrivial equilibrium $x = x^*(\mu)$ exchange local asymptotic stability as $\mu$ passes through $0$.

## Proof idea

By the fundamental theorem of calculus and $f(0, \mu) = 0$, write $f(x, \mu) = x\,g(x, \mu)$ where $g(x, \mu) = \int_0^1 f_x(tx, \mu)\,dt$ is $C^1$ near $(0, 0)$, with $g(0, 0) = 0$, $g_x(0, 0) = \tfrac{1}{2} f_{xx}(0, 0) \ne 0$, and $g_\mu(0, 0) = f_{x\mu}(0, 0) \ne 0$. Applying the implicit function theorem to $g(x, \mu) = 0$ produces the unique branch $x^*(\mu)$ with $(x^*)'(0) = -2 f_{x\mu}(0, 0)/f_{xx}(0, 0)$. Differentiating $f = x g$ along $x = x^*(\mu)$ gives

$$
f_x\bigl(x^*(\mu), \mu\bigr) = x^*(\mu)\, g_x\bigl(x^*(\mu), \mu\bigr) = -f_{x\mu}(0, 0)\,\mu + o(\mu).
$$

## Expansion

Statement prerequisites:

- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)

Proof prerequisites:

- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)
- [Stability from the sign of `F` on both sides of a zero](../stability-of-equilibria/is-lyapunov-stable-of-pos-of-neg.md)
- [Instability from the sign of `F` below a zero](../stability-of-equilibria/not-is-lyapunov-stable-of-neg.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4 (Sotomayor's transcritical conditions, pp. 149–150).
- S. Wiggins, [*Introduction to Applied Nonlinear Dynamical Systems and Chaos*](https://doi.org/10.1007/b97481), 2nd ed., Springer, 2003, Chapter 20, Section 20.1 (transcritical bifurcation).
