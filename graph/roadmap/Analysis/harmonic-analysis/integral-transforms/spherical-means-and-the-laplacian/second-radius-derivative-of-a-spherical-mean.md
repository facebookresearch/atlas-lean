# Second radius derivative of a spherical mean

Let $\Omega\subseteq\mathbb R^n$ be open, $n\ge1$, and let $u:\Omega\to\mathbb R$ be $C^2$. Fix $x\in\Omega$. Write $S=\{\omega:|\omega|=1\}$ and, for real $r$ near zero, set

$$
M_x(r)=\frac{1}{\sigma(S)}\int_S u(x+r\omega)\,d\sigma(\omega),
$$

where $\sigma$ is surface measure. Suppose $u(x)\le M_x(r)$ for every sufficiently small positive $r$. The function $M_x$ is even and $C^2$ near zero, with $M_x(0)=u(x)$, $M_x'(0)=0$, and

$$
M_x''(0)=\frac{1}{n}\Delta u(x),
\qquad \Delta u(x)=\sum_{j=1}^{n}\partial_j^2 u(x).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): take the boundary of the unit ball; divide its surface measure by its total area to form the average.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): here the metric is Euclidean and the Laplacian is the sum of the coordinate second derivatives.

## Proof depends on

- [Averages of coordinate products on the unit sphere](averages-of-coordinate-products-on-the-unit-sphere.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Hessian entries as second Fréchet derivatives](../../../real-functions/multivariable-calculus/hessian-matrix/hessian-matrix-eq-fderiv-fderiv.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Expansion

Attach the antipodal invariance and the local domination for twice differentiating the spherical integral along the radius in Driver’s proof of Proposition 43.14, pp. 906–907.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=127), UC San Diego lecture notes, June 9, 2003, §43.1, proof of Proposition 43.14, normalized spherical averages (43.24), the signed-radius calculation and (43.25), printed p. 906, with the moment computation on p. 907.
