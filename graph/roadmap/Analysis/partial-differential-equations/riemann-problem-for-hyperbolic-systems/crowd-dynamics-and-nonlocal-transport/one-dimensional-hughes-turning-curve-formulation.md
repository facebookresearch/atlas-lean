# Turning-curve reduction of the one-dimensional Hughes pedestrian model

On the corridor $[-1, 1]$ with exits at both ends, and for densities bounded away from the jam density, the Hughes eikonal equation has exactly one solution whose derivative changes sign only once, at a turning point $x_m(t)$ that equalizes the travel costs to the two exits; the model then splits into two scalar conservation laws.

Let $v \in C^2([0, 1])$ be a speed with $v' < 0$, $v(0) = 1$ and $v(1) = 0$, such that the flux $f(\rho) = \rho\, v(\rho)$ is strictly concave, and let $c(\rho) = 1/v(\rho)$ be the running cost on $[0, 1)$. Consider the one-dimensional Hughes model on $[-1, 1]$,

$$
\rho_t - \bigl(\rho\, v(\rho)^2\, \phi_x\bigr)_x = 0, \qquad v(\rho)\, |\phi_x| = 1, \qquad \phi(t, \pm 1) = 0.
$$

Fix $t \ge 0$ and $\delta \in (0, 1)$, and let $\rho(t, \cdot) : [-1, 1] \to [0, 1 - \delta]$ be measurable. Then the eikonal equation can be written $|\phi_x| = c(\rho)$, and its solutions are Lipschitz.

**Theorem (Amadori–Di Francesco).** Among the Lipschitz functions $\phi(t, \cdot)$ on $[-1, 1]$ with $|\phi_x(t, x)| = c(\rho(t, x))$ for a.e. $x$ and $\phi(t, \pm 1) = 0$, which may be many, there is exactly one with a single **turning point**: a point $x_m(t) \in (-1, 1)$ with $\phi_x(t, x) > 0$ for a.e. $x \in (-1, x_m(t))$ and $\phi_x(t, x) < 0$ for a.e. $x \in (x_m(t), 1)$. It is

$$
\phi(t, x) = \int_{-1}^{x} c\bigl(\rho(t, y)\bigr)\, dy \quad (-1 < x < x_m(t)), \qquad \phi(t, x) = \int_{x}^{1} c\bigl(\rho(t, y)\bigr)\, dy \quad (x_m(t) < x < 1),
$$

and its turning point is the unique solution of

$$
\int_{-1}^{x_m(t)} c\bigl(\rho(t, y)\bigr)\, dy = \int_{x_m(t)}^{1} c\bigl(\rho(t, y)\bigr)\, dy.
$$

With this choice of $\phi$, the conservation law becomes $\rho_t - f(\rho)_x = 0$ for $-1 < x < x_m(t)$ and $\rho_t + f(\rho)_x = 0$ for $x_m(t) < x < 1$.

## Remarks

The source's claims beyond the statement above. Amadori and Di Francesco write: "Such a choice can be motivated by the use of semi-concave solutions for (14), i.e. solutions $\phi$ such that $\phi_{xx}$ is bounded from above in the sense of distributions" (Section 2.1, about the choice of the solution with one turning point).

## Depends on

- [Hughes macroscopic pedestrian flow model](hughes-macroscopic-pedestrian-flow-model.md)

## Proof depends on

- [Hughes macroscopic pedestrian flow model](hughes-macroscopic-pedestrian-flow-model.md)

## Sources

- [D. Amadori and M. Di Francesco, The one-dimensional Hughes model for pedestrian flow: Riemann-type solutions, *Acta Math. Sci.* 32 (2012), 259–280](https://doi.org/10.1016/S0252-9602(12)60016-2), Section 2, eqs. (7)–(11), and Section 2.1, eqs. (14)–(18); the source writes $f$ for the speed and $g$ for the flux.
