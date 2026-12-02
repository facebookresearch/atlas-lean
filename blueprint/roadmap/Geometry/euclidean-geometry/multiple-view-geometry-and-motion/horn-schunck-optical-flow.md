# Horn–Schunck optical flow

Optical flow is the apparent velocity field of brightness patterns in an image sequence. Horn and Schunck estimate it by combining a pointwise brightness-constancy constraint, which fixes only one velocity component, with a smoothness penalty. The flow then becomes the minimizer of a quadratic energy.

**Brightness constancy.** Let $E(x, y, t)$ be the image brightness. The *brightness constancy assumption* is a modelling hypothesis: the brightness of each moving pattern point is constant, $\tfrac{d}{dt} E(x(t), y(t), t) = 0$. With $(u, v) = (\dot x, \dot y)$, the chain rule gives the *optical flow constraint*

$$E_x u + E_y v + E_t = 0 .$$

This is one linear equation in two unknowns, so only the component of $(u, v)$ along the brightness gradient is determined pointwise, namely $-E_t / \sqrt{E_x^2 + E_y^2}$ where $\nabla E \ne 0$. The tangential component is not determined. This is the *aperture problem*.

**Horn–Schunck model.** On an image domain $\Omega$ and for a weight $\alpha > 0$, the flow is defined as a minimizer of

$$\mathcal E(u, v) = \iint_\Omega \Big( (E_x u + E_y v + E_t)^2 + \alpha^2 \big(|\nabla u|^2 + |\nabla v|^2\big) \Big)\, dx\, dy .$$

Its Euler–Lagrange equations are

$$E_x^2 u + E_x E_y v = \alpha^2 \Delta u - E_x E_t, \qquad E_x E_y u + E_y^2 v = \alpha^2 \Delta v - E_y E_t,$$

with the natural boundary conditions $\partial u / \partial n = \partial v / \partial n = 0$ on $\partial\Omega$.

**Discretization and iteration.** Approximate the Laplacian by $\Delta u \approx \kappa(\bar u - u)$, where $\bar u$ is a weighted local average and $\kappa > 0$ is fixed by the averaging stencil, and put $\beta = \kappa\alpha^2$. Horn and Schunck give $\kappa=3$ for their eight-neighbor stencil at unit grid spacing (§8); writing $\beta$ keeps the stencil factor explicit in the update. The discrete equations become

$$(\beta + E_x^2 + E_y^2)(u - \bar u) = -E_x\,(E_x \bar u + E_y \bar v + E_t), \qquad (\beta + E_x^2 + E_y^2)(v - \bar v) = -E_y\,(E_x \bar u + E_y \bar v + E_t).$$

At a pixel with $\nabla E\ne 0$, the solution lies on the line through $(\bar u, \bar v)$ perpendicular to the constraint line. Horn and Schunck solve the resulting sparse system iteratively:

$$u^{k+1} = \bar u^{k} - \frac{E_x (E_x \bar u^{k} + E_y \bar v^{k} + E_t)}{\beta + E_x^2 + E_y^2}, \qquad v^{k+1} = \bar v^{k} - \frac{E_y (E_x \bar u^{k} + E_y \bar v^{k} + E_t)}{\beta + E_x^2 + E_y^2} .$$

**Constrained model.** Section 11 of Horn and Schunck treats the formal limit $\alpha\to 0$: impose $E_x u + E_y v + E_t=0$ exactly and minimize the smoothness term among fields satisfying that constraint. This is not the unconstrained energy obtained by simply setting $\alpha=0$.

**Model limitations.** Brightness constancy need not hold under illumination change or at occlusion boundaries. A quadratic data term is sensitive to outliers, and the smoothness term can blur true motion discontinuities.

## Depends on

None.

## Proof depends on

None.

## Expansion

Derive the coupled spatial Euler–Lagrange equations by varying each component of the flow and integrating its gradient term by parts; specify either fixed variations at the boundary or the natural normal-derivative conditions. The brightness constraint alone does not identify both velocity components.

## Sources

- B. K. P. Horn and B. G. Schunck, "Determining optical flow", *Artificial Intelligence* 17(1–3) (1981), 185–203, [doi:10.1016/0004-3702(81)90024-2](https://doi.org/10.1016/0004-3702(81)90024-2). [Open journal article (PDF)](https://cmor-faculty.rice.edu/~zhang/caam699/opt-flow/horn81.pdf), Section 4 (optical flow constraint and Fig. 1), Section 5 (smoothness constraint), Section 8 (Laplacian approximation), Section 9 (minimization and Euler–Lagrange equations), Section 10 (local-average form), Section 11 (formal constrained model, p. 193), Section 12 (iterative solution and natural boundary conditions, p. 193).
- E. Meinhardt-Llopis, J. Sánchez and D. Kondermann, "Horn–Schunck optical flow with a multi-scale strategy", *Image Processing On Line* 3 (2013), 151–172, [doi:10.5201/ipol.2013.20](https://doi.org/10.5201/ipol.2013.20). Section 1 (brightness constancy, equation (3), aperture problem and normal flow (4)), Section 2 (energy (5), Euler–Lagrange equations (6), local-average form (8)).
