# Existence of weak entropy solutions for the one-dimensional Hughes model

For the one-dimensional Hughes model with speed $v(\rho) = 1 - \rho$ and running cost $c(\rho) = 1/(1 - \rho)$, Amadori, Goatin and Rosini prove existence of entropy weak solutions for even data below the jam density, with a stationary turning curve and a vacuum around it, and global existence for BV data under an explicit smallness condition.

Let $\Omega = (-1, 1)$, $v(\rho) = 1 - \rho$, $c(\rho) = 1/v(\rho)$ and $f(\rho) = \rho\, v(\rho) = \rho(1 - \rho)$, and write $[z]_+ = \max\{z, 0\}$. The one-dimensional Hughes model with homogeneous Dirichlet conditions $\rho(t, \pm 1) = 0$, $\phi(t, \pm 1) = 0$ and initial datum $\bar{\rho} \in L^\infty(\Omega)$ with $\|\bar{\rho}\|_{L^\infty(\Omega)} < 1$ is rewritten as

$$
\partial_t \rho + \partial_x\bigl(\operatorname{sgn}(x - \xi(t))\, f(\rho)\bigr) = 0, \qquad \int_{-1}^{\xi(t)} c\bigl(\rho(t, x)\bigr)\, dx = \int_{\xi(t)}^{1} c\bigl(\rho(t, x)\bigr)\, dx,
$$

where the second equation defines the **turning curve** $x = \xi(t)$. An **entropy weak solution** is meant in the sense of the source's Definition 1: Kružkov entropy inequalities for the flux $\operatorname{sgn}(x - \xi(t))\, f(\rho)$ with initial datum $\bar{\rho}$, the Bardos–LeRoux–Nédélec boundary terms $[f(\rho(t, -1^+)) - f(k)]$ and $[f(\rho(t, 1^-)) - f(k)]$ at $x = \pm 1$, and the term $2 f(k)\, \psi(t, \xi(t))$ along the turning curve, for every $k \in [0, 1]$ and every nonnegative test function $\psi$.

**Theorem (Amadori–Goatin–Rosini).**

1. (**Symmetric case.**) For every even initial datum $\bar{\rho} \in L^\infty(\Omega; [0, 1))$ with $\|\bar{\rho}\|_{L^\infty(\Omega)} < 1$ ($\bar{\rho}(-x) = \bar{\rho}(x)$ for a.e. $x$) there is a unique entropy weak solution $\rho$ with $\rho(t, \cdot)$ even for all $t > 0$ (Theorem 2). Its turning curve is $\xi \equiv 0$, it satisfies $\rho(t, 0^\pm) = 0$ for all $t > 0$, and it vanishes in a region containing $\{(t, x) : t > 0,\ |x| < (1 - \|\bar{\rho}\|_{L^\infty(\Omega)})\, t\}$ (proof of Theorem 2).
2. (**General case.**) If $\bar{\rho} \in \mathrm{BV}(\Omega)$ satisfies

    $$
    3\|\bar{\rho}\|_{L^\infty(\Omega)} + \mathrm{TV}\bigl(c(\bar{\rho})\bigr) + \bigl[c(\bar{\rho}(-1^+)) - c(1/2)\bigr]_+ + \bigl[c(\bar{\rho}(1^-)) - c(1/2)\bigr]_+ < 2,
    $$

    then there is an entropy weak solution defined globally in time (Theorem 3). In the wave-front tracking proof, the limit turning curve $\xi$ is Lipschitz with Lipschitz constant $1 - \|\bar{\rho}\|_{L^\infty(\Omega)}$, evolves in a cone where $\rho$ vanishes, and satisfies the equal-cost condition above (proof of Theorem 3).

## Depends on

- [Turning-curve reduction of the one-dimensional Hughes pedestrian model](one-dimensional-hughes-turning-curve-formulation.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Turning-curve reduction of the one-dimensional Hughes pedestrian model](one-dimensional-hughes-turning-curve-formulation.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Sources

- [D. Amadori, P. Goatin, and M. D. Rosini, Existence results for Hughes' model for pedestrian flows, *J. Math. Anal. Appl.* 420 (2014), 387–406](https://doi.org/10.1016/j.jmaa.2014.05.072), Section 1: eqs. (1)–(4), Definition 1, Theorems 2 and 3 with condition (7), and Section 3 (proof of Theorem 3) (numbering of hal-00872851v1).
