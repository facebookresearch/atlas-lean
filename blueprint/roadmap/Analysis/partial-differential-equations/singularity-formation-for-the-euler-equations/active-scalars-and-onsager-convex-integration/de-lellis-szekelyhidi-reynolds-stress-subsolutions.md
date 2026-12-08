# De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions

Reformulating the incompressible Euler equations as a differential inclusion via the Euler–Reynolds system introduces a symmetric trace-free Reynolds stress tensor $\mathring{R}$ whose elimination by high-frequency oscillatory perturbations builds wild weak solutions.

Let $d \ge 2$ and let $\Omega$ be $\mathbb{T}^d$ or $\mathbb{R}^d$ on a time interval $I \subseteq \mathbb{R}$.

1. **Euler–Reynolds system:** A triple $(v, p, \mathring{R})$ consisting of a velocity field $v : \Omega \times I \to \mathbb{R}^d$, scalar pressure $p : \Omega \times I \to \mathbb{R}$, and symmetric trace-free matrix field $\mathring{R} : \Omega \times I \to \mathcal{S}_0^{d \times d}$ ($\operatorname{tr} \mathring{R} = 0$) solves the **Euler–Reynolds system** if

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \operatorname{div} \mathring{R}, \qquad \operatorname{div} v = 0
$$

in the sense of distributions. Exact weak solutions of the incompressible Euler equations correspond precisely to $\mathring{R} \equiv 0$.

2. **Strict subsolution for prescribed kinetic energy density:** Given a continuous nonnegative energy profile $\bar{e} : \Omega \times I \to [0, \infty)$, a **strict subsolution** associated with $\bar{e}$ is a smooth tuple $(v, u, q)$ (where $u$ takes values in $\mathcal{S}_0^{d \times d}$) solving the linear system $\partial_t v + \operatorname{div} u + \nabla q = 0$, $\operatorname{div} v = 0$, together with the pointwise spectral constraint

$$
\lambda_{\max}\left( v \otimes v - u - \frac{2}{d} \bar{e} \, I_d \right) < 0 \qquad \text{on } \Omega \times I.
$$

## Remarks

The matrix inequality $\lambda_{\max}(v \otimes v - u - \frac{2}{d}\bar{e}I_d) < 0$ characterizes the interior of the wave-cone convex hull of the Tartar constitutive set $\{u = v \otimes v - \frac{1}{d}|v|^2 I_d, \; \frac{1}{2}|v|^2 = \bar{e}\}$ (De Lellis and Székelyhidi 2009, Section 3).

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

None.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Sections 2–3, [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).
- C. De Lellis and L. Székelyhidi Jr., *Dissipative continuous Euler flows*, Invent. Math. 193(2) (2013), 377–407, Section 2, [DOI:10.1007/s00222-012-0429-9](https://doi.org/10.1007/s00222-012-0429-9).
