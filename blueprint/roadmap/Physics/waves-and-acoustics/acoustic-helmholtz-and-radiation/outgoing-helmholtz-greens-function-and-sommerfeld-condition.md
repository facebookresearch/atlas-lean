# Outgoing three-dimensional Helmholtz Green's function and Sommerfeld radiation condition

For wavenumber $k > 0$ in $\mathbb{R}^3$, the spherical wave $G_k(\mathbf{x}, \mathbf{y}) = e^{ik r}/(4\pi r)$ ($r = |\mathbf{x}-\mathbf{y}|$) is the unique fundamental solution of $(\Delta + k^2)G_k = -\delta_{\mathbf{y}}$ obeying the Sommerfeld outgoing radiation condition.

**Theorem.** Let $k > 0$ and fix $\mathbf{y} \in \mathbb{R}^3$. Define the outgoing free-space Green's function on $\mathbb{R}^3 \setminus \{\mathbf{y}\}$ by

$$
G_k(\mathbf{x}, \mathbf{y}) = \frac{e^{ik|\mathbf{x} - \mathbf{y}|}}{4\pi|\mathbf{x} - \mathbf{y}|}.
$$

**1. Fundamental solution.** $G_k(\cdot, \mathbf{y}) \in L^1_{\mathrm{loc}}(\mathbb{R}^3)$ is smooth on $\mathbb{R}^3 \setminus \{\mathbf{y}\}$, solves $(\Delta_{\mathbf{x}} + k^2)G_k(\mathbf{x}, \mathbf{y}) = 0$ for $\mathbf{x} \ne \mathbf{y}$, and satisfies in the sense of distributions on $\mathbb{R}^3$:

$$
(\Delta_{\mathbf{x}} + k^2)G_k(\mathbf{x}, \mathbf{y}) = -\delta(\mathbf{x} - \mathbf{y}),
$$

meaning that for every test function $\varphi \in C_c^\infty(\mathbb{R}^3)$,

$$
\int_{\mathbb{R}^3} G_k(\mathbf{x}, \mathbf{y})\big(\Delta\varphi(\mathbf{x}) + k^2\varphi(\mathbf{x})\big)\,d^3 x = -\varphi(\mathbf{y}).
$$

**2. Sommerfeld outgoing radiation condition and uniqueness.** With $r = |\mathbf{x} - \mathbf{y}|$, $G_k$ satisfies $\partial_r G_k - ik G_k = -\frac{e^{ikr}}{4\pi r^2}$, hence the **three-dimensional Sommerfeld radiation condition** uniformly over all directions:

$$
\lim_{|\mathbf{x}| \to \infty} |\mathbf{x}|\left(\frac{\partial G_k}{\partial |\mathbf{x}|} - ik G_k\right) = 0.
$$

Furthermore, $G_k(\cdot, \mathbf{y})$ is the **unique** fundamental solution of $(\Delta + k^2)G = -\delta_{\mathbf{y}}$ satisfying the Sommerfeld radiation condition (distinguishing it from the incoming solution $\frac{e^{-ikr}}{4\pi r}$ and standing-wave combinations $\frac{\cos(kr)}{4\pi r}$).

## Context

With the $e^{-i\omega t}$ time convention, $e^{ikr}/r$ propagates outward ($kr - \omega t$ constant); the Sommerfeld condition selects physical radiation escaping to infinity and eliminates unphysical incoming waves.

## Depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md)

## Proof depends on

- [Linearized acoustic wave equation, Helmholtz equation and characteristic impedance](linearized-acoustic-helmholtz-equation.md)

## Expansion

In spherical coordinates centered at $\mathbf{y}$, $\Delta(f(r)/r) = f''(r)/r$ for $r > 0$, so $f(r) = e^{ikr}/(4\pi)$ solves $(\Delta + k^2)G_k = 0$ on $r > 0$. Applying Green's second identity on $\mathbb{R}^3 \setminus B_\varepsilon(\mathbf{y})$ against $\varphi \in C_c^\infty(\mathbb{R}^3)$ and letting $\varepsilon \to 0^+$ evaluates the shrinking-sphere flux integral to $-\varphi(\mathbf{y})$. Uniqueness follows from Rellich's lemma: the difference $w$ of two radiating fundamental solutions solves $(\Delta + k^2)w = 0$ everywhere on $\mathbb{R}^3$ and satisfies the Sommerfeld condition, forcing $w \equiv 0$.

## Sources

- A. Sommerfeld, *Partial Differential Equations in Physics* (Academic Press, 1949), Section 28, pp. 188–195.
- D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed. (Springer, 2019), Chapter 2, Sections 2.1–2.2, [doi.org](https://doi.org/10.1007/978-3-030-30351-8).
- A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer, 2019), Chapter 4, [doi.org](https://doi.org/10.1007/978-3-030-11214-1).
