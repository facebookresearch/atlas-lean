# Pitchfork bifurcation normal form

Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of $(0, 0)$ symmetric under $(x, \mu) \mapsto (-x, \mu)$, and let $f \in C^3(U, \mathbb{R})$ be odd in $x$ with $f_x(0, 0) = 0$, $f_{x\mu}(0, 0) \ne 0$, and $f_{xxx}(0, 0) \ne 0$. Then a symmetric pair of nontrivial equilibria bifurcates from $x = 0$ on one side of $\mu = 0$.

## Statement

Under the hypotheses above, oddness gives $f(0, \mu) = 0$ and $f_{xx}(0, \mu) = 0$ for all $(0, \mu) \in U$. There exist $\delta > 0$, $\varepsilon > 0$, and a unique even function $\varphi \in C^2((-\delta, \delta), (-\varepsilon, \varepsilon))$ with

$$
\varphi(0) = 0, \qquad \varphi'(0) = 0, \qquad \varphi''(0) = -\frac{f_{xxx}(0, 0)}{3\, f_{x\mu}(0, 0)} \ne 0,
$$

such that the equilibria of $\dot{x} = f(x, \mu)$ in $(-\delta, \delta) \times (-\varepsilon, \varepsilon)$ consist of the trivial line $x = 0$ together with the symmetric curve $\mu = \varphi(x)$. Define the pitchfork orientation sign

$$
\sigma = -\operatorname{sgn}\!\left(\frac{f_{xxx}(0, 0)}{f_{x\mu}(0, 0)}\right) \in \{-1, +1\}.
$$

Shrinking $\delta, \varepsilon > 0$ if necessary:

1. For $\sigma \mu \le 0$, $x = 0$ is the unique equilibrium in $(-\delta, \delta)$.
2. For $\sigma \mu > 0$, there are exactly two nonzero equilibria $\pm x^*(\mu) \in (-\delta, \delta) \setminus \{0\}$, both hyperbolic with

    $$
    f_x(0, \mu) = f_{x\mu}(0, 0)\,\mu + o(\mu), \qquad f_x\bigl(\pm x^*(\mu), \mu\bigr) = -2\, f_{x\mu}(0, 0)\,\mu + o(\mu).
    $$

When $f_{xxx}(0, 0) < 0$ (supercritical pitchfork), the bifurcating pair $\pm x^*(\mu)$ is locally asymptotically stable; when $f_{xxx}(0, 0) > 0$ (subcritical pitchfork), the bifurcating pair is unstable.

## Proof idea

Write $f(x, \mu) = x\,h(x, \mu)$ where $h(x, \mu) = \int_0^1 f_x(tx, \mu)\,dt$ is $C^2$ and even in $x$, with $h(0, 0) = 0$, $h_x(0, 0) = 0$, $h_\mu(0, 0) = f_{x\mu}(0, 0) \ne 0$, and $h_{xx}(0, 0) = \tfrac{1}{3} f_{xxx}(0, 0) \ne 0$. Applying the saddle-node implicit-function analysis to $h(x, \mu) = 0$ gives the even fold $\mu = \varphi(x)$ with $\varphi''(0) = -h_{xx}(0, 0)/h_\mu(0, 0)$. On the nontrivial branch,

$$
f_x(x, \varphi(x)) = x\, h_x(x, \varphi(x)) = \frac{1}{3} f_{xxx}(0, 0)\, x^2 + o(x^2) = -2\, f_{x\mu}(0, 0)\,\varphi(x) + o(\varphi(x)).
$$

## Depends on

- [Lyapunov stability of an equilibrium of real solutions](../stability-of-equilibria/is-lyapunov-stable.md)

## Proof depends on

- [Saddle-node bifurcation normal form](saddle-node-bifurcation-normal-form.md)
- [Stability from the sign of `F` on both sides of a zero](../stability-of-equilibria/is-lyapunov-stable-of-pos-of-neg.md)
- [Instability from the sign of `F` below a zero](../stability-of-equilibria/not-is-lyapunov-stable-of-neg.md)

## Sources

- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4 (pitchfork bifurcation, pp. 150–151).
- S. Wiggins, [*Introduction to Applied Nonlinear Dynamical Systems and Chaos*](https://doi.org/10.1007/b97481), 2nd ed., Springer, 2003, Chapter 20, Section 20.1 (pitchfork bifurcation).
