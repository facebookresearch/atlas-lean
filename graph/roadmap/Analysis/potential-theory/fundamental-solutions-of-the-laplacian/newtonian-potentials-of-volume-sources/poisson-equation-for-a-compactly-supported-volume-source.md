# Poisson equation for a compactly supported volume source

For $n\ge1$, write $s_{n-1}$ for the surface area of the unit sphere in $\mathbb R^n$. For $z\ne0$ put

$$
\Phi_n(z)=\begin{cases}
|z|^{2-n}/((n-2)s_{n-1}), &n\ne2,\\
-\log|z|/(2\pi), &n=2.
\end{cases}
$$

Let $\rho:\mathbb R^n\to\mathbb R$ be twice continuously differentiable and zero outside a compact set. Define the volume potential

$$
U(x)=\int_{\mathbb R^n}\Phi_n(x-y)\rho(y)\,dy.
$$

Then $U$ is $C^2$ and its classical Laplacian satisfies

$$
\Delta U(x)=\int_{\mathbb R^n}\Phi_n(y)(\Delta\rho)(x-y)\,dy=-\rho(x).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): take the boundary of the unit ball.
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): in the Euclidean metric, $\Delta$ is the sum of the coordinate second derivatives.

## Proof depends on

- [Local integrability of the Newtonian and logarithmic kernels](local-integrability-of-the-newtonian-and-logarithmic-kernels.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): use $y\mapsto x-y$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach the identity testing the normalized kernel against the Laplacian of a compactly supported $C^2$ function, Driver’s Corollary 43.7, (43.13), p. 902, used in the compact-source proof of Theorem 43.9, p. 903.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=125), UC San Diego lecture notes, June 9, 2003, Chapter 43, Notation 43.3, (43.4)–(43.5), p. 898; Corollary 43.7, (43.13), p. 902; Theorem 43.9 and the first, compactly supported case of its proof, p. 903.

## Related topics

- [Newton Potential](../../../../Biology/pattern-formation/chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/newton-potential.md): the corresponding volume integral in dimension two.
