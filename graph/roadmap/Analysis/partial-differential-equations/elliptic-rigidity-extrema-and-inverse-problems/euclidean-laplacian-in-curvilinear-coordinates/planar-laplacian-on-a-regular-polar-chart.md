# Planar Laplacian on a regular polar chart

In a planar polar chart $x=(r\cos\theta,r\sin\theta)$, $r>0$, take a local branch of the angular coordinate and set $U(r,\theta)=u(x)$ for real $C^2$ data. The Euclidean Laplacian at the corresponding point is

$$(\Delta u)(x)=\partial_r^2U+\frac1r\partial_rU+\frac1{r^2}\partial_\theta^2U.$$

The formula is on the regular chart; it does not assign values to the singular coefficients at the origin.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Divergence form of the Euclidean Laplacian in a chart](divergence-form-of-the-euclidean-laplacian-in-a-chart.md): the polar metric is $\operatorname{diag}(1,r^2)$ with density $r$. The two divergence terms are $r^{-1}\partial_r(r\partial_rU)$ and $r^{-2}\partial_\theta^2U$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=229), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.1, polar coordinate definitions and (6.3.3), p. 219; metric, gradient pairing and integration-by-parts derivation, (6.3.4)–(6.3.6), pp. 220–221. The formula is stated before Exercise 6.3.2 and the subsequent text gives the integral derivation.
