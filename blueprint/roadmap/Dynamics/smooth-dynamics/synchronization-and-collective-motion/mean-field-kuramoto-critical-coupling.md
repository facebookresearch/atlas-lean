# Mean-field Kuramoto critical coupling and square-root onset

Let $g : \mathbb{R} \to [0, \infty)$ be an even, continuous, unimodal probability density that is strictly decreasing on $[0, \infty)$ with $g(0) > 0$. The Kuramoto self-consistency equation has a positive solution $r(K) \in (0, 1)$ if and only if $K > K_c = \frac{2}{\pi g(0)}$, and it grows like $\sqrt{K - K_c}$ near $K_c$ when $g''(0) < 0$.

## Statement

Assume $g : \mathbb{R} \to [0, \infty)$ is an even, continuous probability density with $g(0) > 0$ that is strictly decreasing on $[0, \infty)$. Define the **Kuramoto critical coupling**

$$
K_c = \frac{2}{\pi\, g(0)} > 0.
$$

Then for $K > 0$, the reduced self-consistency equation $\Phi_K(r) = r$ ($r > 0$) satisfies:

1. (**Subcritical incoherence.**) For $0 < K \le K_c$, there is no solution $r > 0$, so $r = 0$ is the unique nonnegative fixed point of $\Phi_K$.
2. (**Supercritical partial synchronization.**) For every $K > K_c$, there exists a solution $r(K) \in (0, 1)$ of $r = \Phi_K(r)$.
3. (**Square-root scaling law.**) If in addition $g$ is $C^2$ in a neighborhood of $0$ with $g''(0) < 0$, then $r(K)$ grows like $\sqrt{K - K_c}$ as $K \downarrow K_c$.

## Proof idea

Define

$$
F(x) = \int_{-\pi/2}^{\pi/2} \cos^2\theta\, g(x \sin\theta)\, d\theta \qquad (x \ge 0).
$$

Because $g$ is even, continuous, and strictly decreasing on $[0, \infty)$, $F$ is continuous and strictly decreasing on $[0, \infty)$, with $F(0) = \frac{\pi}{2} g(0) = 1 / K_c$ and $\lim_{x \to \infty} F(x) = 0$ by dominated convergence. Substituting $\omega = x\sin\theta$ gives

$$
x F(x) = \int_{-x}^x \sqrt{1 - (\omega / x)^2}\, g(\omega)\, d\omega < \int_{-x}^x g(\omega)\, d\omega \le 1,
$$

so any solution $x = K r$ of $F(x) = 1/K$ satisfies $r = x / K = x F(x) \in (0, 1)$. By strict monotonicity and the intermediate value theorem, $F(x) = 1/K$ has a unique solution $x > 0$ if and only if $1/K < F(0) = 1/K_c$, i.e., $K > K_c$. When $g$ is $C^2$ at $0$ with $g''(0) < 0$, Taylor expansion gives $F(x) = \frac{\pi}{2} g(0) + \frac{\pi}{16} g''(0) x^2 + o(x^2)$ (using $\int_{-\pi/2}^{\pi/2} \cos^2\theta \sin^2\theta\, d\theta = \pi/8$), which solves $K F(K r) = 1$ to yield the claimed square-root law.

## Depends on

- [Mean-field Kuramoto self-consistency equation](mean-field-kuramoto-self-consistency-equation.md)

## Proof depends on

- [Mean-field Kuramoto self-consistency equation](mean-field-kuramoto-self-consistency-equation.md)

## Sources

- S. H. Strogatz, ["From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators"](https://doi.org/10.1016/S0167-2789(00)00094-4), *Physica D* 143 (2000), no. 1–4, 1–20, Section 3, Equations (3.16)–(3.19).
- J. A. Acebrón, L. L. Bonilla, C. J. Pérez Vicente, F. Ritort, and R. Spigler, ["The Kuramoto model: A simple paradigm for synchronization phenomena"](https://doi.org/10.1103/RevModPhys.77.137), *Reviews of Modern Physics* 77 (2005), no. 1, 137–185, Section II.B, Equations (16)–(20).
