# Newtonian volume potential of a radial source

Let $n\ge3$, let $\sigma_n$ denote the area of the unit sphere in $\mathbb R^n$, and write $f(x)=F(|x|)$ for a radial volume density. With the sign convention $\Delta u=f$, the whole-space Newtonian potential normalized at infinity is the volume potential

$$u(x)=-\frac{1}{(n-2)\sigma_n}\int_{\mathbb R^n}|x-y|^{2-n} F(|y|)\,dy.$$

Here one considers sources for which the Newtonian integrand is Lebesgue integrable at the observation points in question and the potential tends to zero at infinity, as for smooth compactly supported densities. The radial profile of the potential is denoted $U(r)$, $r=|x|$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Radial functions on $\mathbb{R}^n$](../../../function-spaces/radial-sobolev-embedding/is-radial.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=268), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.1, (7.2.8), p. 253; §7.2, Definition 7.2.2(a), p. 254; §7.2.3, Theorem 7.2.3, (7.2.10)–(7.2.13), p. 255; §7.3.1, radial setup, p. 258. Theorem 7.2.3 uses sufficiently fast decay for the Poisson solution; here the displayed convolution defines the potential where the ordinary integral converges, with the stated normalization.
