# Euclidean regularity at a non-extremal horizon

A two-dimensional metric $f(r)\,d\tau^2 + dr^2/f(r)$ near a simple zero $r_0$ of $f$ closes up smoothly at $r = r_0$ exactly when $\tau$ is periodic with period $2\pi/\kappa$, where $\kappa = f'(r_0)/2$. Any other period leaves a conical singularity of angle $\kappa\beta$.

Let $r_0 \in \mathbb{R}$, $r_1 \in (r_0, \infty]$, and let $f \colon [r_0, r_1) \to \mathbb{R}$ be $C^\infty$ with

$$
f(r_0) = 0, \qquad f'(r_0) > 0, \qquad f > 0 \text{ on } (r_0, r_1) .
$$

Put $\kappa = f'(r_0)/2$. For $\beta > 0$ let $D_\beta$ be the space obtained from $(r_0, r_1) \times (\mathbb{R}/\beta\mathbb{Z})$ by adding one point $o$ at $r = r_0$, topologized as a disc with polar radius $\rho(r) = \int_{r_0}^{r} f(s)^{-1/2}\, ds$ and polar angle $\theta = 2\pi\tau/\beta$, and consider on $D_\beta \setminus \{o\}$ the Riemannian metric

$$
g_E = f(r)\, d\tau^2 + \frac{dr^2}{f(r)} .
$$

1. $\rho$ is finite, increasing and $C^\infty$ on $(r_0, r_1)$, with $\rho(r) = \sqrt{2(r - r_0)/\kappa}\, \big(1 + O(r - r_0)\big)$, and in the coordinates $(\rho, \theta)$, $g_E = d\rho^2 + G(\rho)^2 d\theta^2$ with $G(\rho) = \tfrac{\beta}{2\pi}\sqrt{f(r(\rho))}$.
2. The function $\rho \mapsto \sqrt{f(r(\rho))}$ extends to a $C^\infty$ odd function near $\rho = 0$ with derivative $\kappa$ at $0$.
3. $g_E$ extends to a $C^\infty$ Riemannian metric on a neighbourhood of $o$ in $D_\beta$ if and only if $\beta = 2\pi/\kappa$.
4. For $\beta \neq 2\pi/\kappa$, the circles $\rho = \varepsilon$ have length $\kappa\beta\,\varepsilon\,(1 + O(\varepsilon^2))$, so $o$ is a conical point of total angle $\kappa\beta \neq 2\pi$ and $g_E$ has no continuous extension to $o$ that is a Riemannian metric.

*Example.* For the static, spherically symmetric metrics $-f(r)\,dt^2 + dr^2/f(r) + r^2 d\Omega^2$, the substitution $t = -i\tau$ gives $g_E$ on the $(\tau, r)$ factor. For the [Schwarzschild metric](schwarzschild-metric.md), $f = 1 - 2M/r$ and $\kappa = 1/(4M)$, the surface gravity found in the [Rindler limit near the horizon](rindler-limit-near-the-schwarzschild-horizon.md), so the regular period is $8\pi M$ in geometric units; this special case is developed on its own in the companion roadmap pull request [facebookresearch/atlas-lean#12393](https://github.com/facebookresearch/atlas-lean/pull/12393). Calling $1/\beta$ the temperature of the horizon gives the Hawking temperature $\hbar\kappa/(2\pi c k_B)$ in SI units, $\kappa$ being the surface gravity as an acceleration. This identification of the period with an inverse temperature, and its consequence that quantum fields in the Hartle–Hawking state are thermal, are results of quantum field theory in curved spacetime from the cited sources; this page proves only the geometric statement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: $f(s) = 2\kappa(s - r_0)(1 + O(s - r_0))$ makes $f^{-1/2}$ integrable at $r_0$. Part 2: with $x = r - r_0$, $f = x\,u(x)$ for a smooth $u$ with $u(0) = 2\kappa$, and $\rho = \sqrt{x}\, v(x)$ for a smooth positive $v$; inverting, $x$ is a smooth even function of $\rho$ vanishing to second order, so $\sqrt{f} = \sqrt{x u(x)}$ is $\rho$ times a smooth even function. Part 3 is the standard criterion: $d\rho^2 + G(\rho)^2 d\theta^2$ extends smoothly to the origin of the plane, with $\theta$ of period $2\pi$, if and only if $G$ extends to a smooth odd function with $G'(0) = 1$; here $G'(0) = \beta\kappa/(2\pi)$. Part 4 integrates $G$ over the circle. Subgoals for an expansion: the smoothness criterion for rotationally symmetric metrics in polar coordinates, the even-function lemma for the inverse of $\rho$, and the cone-angle computation. Extremal horizons, $f'(r_0) = 0$, are excluded: there $\rho$ diverges and no period is singled out.

## Sources

- G. W. Gibbons and S. W. Hawking, "Action integrals and partition functions in quantum gravity", *Physical Review D* 15 (1977), 2752–2756. [doi:10.1103/PhysRevD.15.2752](https://doi.org/10.1103/PhysRevD.15.2752)
- G. W. Gibbons and S. W. Hawking, "Cosmological event horizons, thermodynamics, and particle creation", *Physical Review D* 15 (1977), 2738–2751. [doi:10.1103/PhysRevD.15.2738](https://doi.org/10.1103/PhysRevD.15.2738)
- J. B. Hartle and S. W. Hawking, "Path-integral derivation of black-hole radiance", *Physical Review D* 13 (1976), 2188–2203. [doi:10.1103/PhysRevD.13.2188](https://doi.org/10.1103/PhysRevD.13.2188)
- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- L. Susskind, The Theoretical Minimum, Cosmology and Black Holes (Winter 2011), lecture 4, "Black hole horizons". [lecture page](https://theoreticalminimum.com/courses/topics-string-theory/2011/winter/lecture-4)
