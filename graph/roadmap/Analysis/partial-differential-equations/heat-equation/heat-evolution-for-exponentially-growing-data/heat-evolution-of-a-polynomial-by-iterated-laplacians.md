# Heat evolution of a polynomial by iterated Laplacians

Let $d\ge1$ and let $q:\mathbb R^d\to\mathbb R$ be a polynomial. Write $\Delta=\sum_{i=1}^d \partial_{x_i}^2$ and $\Delta^k$ for its $k$-fold iterate, with $\Delta^0q=q$. For every $t>0$ and $x\in\mathbb R^d$,

$$
\int_{\mathbb R^d}(2\pi t)^{-d/2}e^{-|x-y|^2/(2t)}q(y)\,dy
=\sum_{k=0}^{\infty}\frac{t^k}{2^k k!}(\Delta^k q)(x).
$$

The kernel here corresponds to the heat equation with diffusivity $1/2$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Multi-index monomial](../../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md): a polynomial is a finite real linear combination of these functions.
- [Fundamental solution of the heat equation](../heat-kernel.md): take time $t/2$ in the kernel for $\partial_t u=\Delta u$.
- [Heat convolution](../heat-convolution.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Gaussian heat evolution does not increase polynomial degree](degree-bound-for-the-heat-evolution-of-a-polynomial.md)
- [The heat kernel solves the heat equation](../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

Attach the heat equation and the uniform initial limit for heat convolution with data of Gaussian growth, Driver’s Propositions 45.4 and 45.6 (§45.1, pp. 952–953), as used for polynomial data in the proof of Lemma 45.7, p. 954.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, §45.1, Lemma 45.7, printed p. 954; equation (45.3), printed p. 949, for the Gaussian with covariance $tI$.
