# Horn–Schunck optical flow

Optical flow is the apparent velocity field of brightness patterns in an image sequence. Horn and Schunck estimate it by combining a pointwise brightness-constancy constraint, which fixes only one velocity component, with a smoothness penalty. The flow is then defined as a minimizer of a quadratic energy.

**Brightness constancy.** Let $E(x, y, t)$ be the image brightness at the point $(x, y)$ of the image plane at time $t$. The *brightness constancy assumption* is a modelling hypothesis: the brightness of each moving pattern point is constant, $\tfrac{d}{dt} E(x(t), y(t), t) = 0$. With $(u, v) = (\dot x, \dot y)$, the chain rule gives the *optical flow constraint*

$$E_x u + E_y v + E_t = 0 .$$

This is one linear equation in two unknowns. Where the spatial gradient $(E_x, E_y)$ is nonzero, it determines only the component of $(u, v)$ along $(E_x, E_y)$, namely $-E_t / \sqrt{E_x^2 + E_y^2}$; the tangential component is not determined. This is the *aperture problem*. Where $(E_x, E_y) = (0, 0)$, the constraint gives no information if $E_t = 0$ and cannot be met if $E_t \ne 0$.

**Horn–Schunck model.** Fix a time $t$ and read $E_x$, $E_y$, $E_t$ as the partial derivatives of $E$ at $(x, y, t)$, as functions of $(x, y)$ alone. Let $\Omega \subset \mathbb R^2$ be a bounded domain with piecewise smooth boundary, let $E$ be continuously differentiable on a neighbourhood of $\overline\Omega \times \{t\}$, and let $\alpha > 0$. The admissible flows are the pairs $(u, v)$ of real functions on $\overline\Omega$ that are twice continuously differentiable up to the boundary. A *Horn–Schunck flow* at time $t$ is any admissible pair that minimizes, among admissible pairs,

$$\mathcal E(u, v) = \iint_\Omega \Big( (E_x u + E_y v + E_t)^2 + \alpha^2 \big(|\nabla u|^2 + |\nabla v|^2\big) \Big)\, dx\, dy ,$$

where $\nabla u = (u_x, u_y)$ and $\nabla v = (v_x, v_y)$ are spatial gradients. The definition asserts neither that a minimizer exists nor that it is unique.

Every Horn–Schunck flow satisfies the Euler–Lagrange equations

$$E_x^2 u + E_x E_y v = \alpha^2 \Delta u - E_x E_t, \qquad E_x E_y u + E_y^2 v = \alpha^2 \Delta v - E_y E_t$$

in $\Omega$, where $\Delta$ is the spatial Laplacian, and the natural boundary conditions $\partial u / \partial n = \partial v / \partial n = 0$ at every point of $\partial\Omega$ where the boundary is smooth.

**Discretization and iteration.** Approximate the Laplacian by $\Delta u \approx \kappa(\bar u - u)$, where $\bar u$ is a weighted local average and $\kappa > 0$ is fixed by the averaging stencil, and put $\beta = \kappa\alpha^2$. Horn and Schunck give $\kappa=3$ for their eight-neighbor stencil at unit grid spacing (§8); writing $\beta$ keeps the stencil factor explicit in the update. The discrete equations become

$$(\beta + E_x^2 + E_y^2)(u - \bar u) = -E_x\,(E_x \bar u + E_y \bar v + E_t), \qquad (\beta + E_x^2 + E_y^2)(v - \bar v) = -E_y\,(E_x \bar u + E_y \bar v + E_t).$$

At a pixel with $(E_x, E_y) \ne (0, 0)$, the solution lies on the line through $(\bar u, \bar v)$ perpendicular to the constraint line. Horn and Schunck solve the resulting sparse system iteratively:

$$u^{k+1} = \bar u^{k} - \frac{E_x (E_x \bar u^{k} + E_y \bar v^{k} + E_t)}{\beta + E_x^2 + E_y^2}, \qquad v^{k+1} = \bar v^{k} - \frac{E_y (E_x \bar u^{k} + E_y \bar v^{k} + E_t)}{\beta + E_x^2 + E_y^2} .$$

**Constrained model.** Section 11 of Horn and Schunck treats the formal limit $\alpha\to 0$: impose $E_x u + E_y v + E_t=0$ exactly and minimize the smoothness term among fields satisfying that constraint. This is not the unconstrained energy obtained by simply setting $\alpha=0$.

**Model limitations.** Brightness constancy need not hold under illumination change or at occlusion boundaries. A quadratic data term is sensitive to outliers, and the smoothness term can blur true motion discontinuities.

## Depends on


- [Horn–Schunck flow as an energy minimizer](horn-schunck-energy-minimizer.md)

## Proof depends on

None.

## Expansion

The remaining theorem is that every Horn–Schunck minimizer satisfies the two interior Euler–Lagrange equations and has zero outward normal derivative in both components at each smooth boundary point. Its proof must show that the derivative of $s\mapsto\mathcal E(u+s\phi,v+s\psi)$ at $s=0$ vanishes for every admissible direction $(\phi,\psi)$, then apply Green’s first identity on a bounded planar domain with piecewise smooth boundary. That identity is the missing prerequisite. Compactly supported directions give the interior equations; arbitrary admissible directions then give the boundary conditions. The theorem should assert neither existence nor uniqueness. In particular, if $E_y\equiv0$ on $\Omega$ and $(u,v)$ is a minimizer, then $(u,v+c)$ is also a minimizer for every real constant $c$, because the energy depends on $v$ only through $\nabla v$.

## Sources

- B. K. P. Horn and B. G. Schunck, "Determining optical flow", *Artificial Intelligence* 17(1–3) (1981), 185–203, [doi:10.1016/0004-3702(81)90024-2](https://doi.org/10.1016/0004-3702(81)90024-2). [First author's copy (PDF)](https://people.csail.mit.edu/bkph/papers/Optical_Flow_OPT.pdf), Sections 2–3 (shading, illumination and occlusion outside the model, pp. 186–187), Section 4 (brightness E(x, y, t), optical flow constraint and Fig. 1, pp. 187–188), Section 5 (smoothness constraint and occluding edges, pp. 188–189), Section 8 (Laplacian approximation, κ = 3, pp. 190–191), Section 9 (minimization and Euler–Lagrange equations by the calculus of variations, p. 191), Section 10 (local-average form and Fig. 4, p. 192), Section 11 (constrained minimization as α² tends to zero, p. 193), Section 12 (iterative solution and zero-normal-derivative natural boundary conditions, p. 193).
- E. Meinhardt-Llopis, J. Sánchez and D. Kondermann, "Horn–Schunck optical flow with a multi-scale strategy", *Image Processing On Line* 3 (2013), 151–172, [doi:10.5201/ipol.2013.20](https://doi.org/10.5201/ipol.2013.20). Section 1 (brightness constancy, equation (3) with ∇I = (I_x, I_y), aperture problem and normal flow (4)), Section 2 (energy (5), Euler–Lagrange equations (6), local-average form (8), sensitivity to noise and oversmoothing).
