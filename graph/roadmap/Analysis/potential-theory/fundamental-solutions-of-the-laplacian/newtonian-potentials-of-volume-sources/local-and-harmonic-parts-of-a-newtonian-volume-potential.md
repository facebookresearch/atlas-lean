# Poisson equation for a Newtonian volume potential and its local and harmonic parts

For $n\ge1$, write $s_{n-1}$ for the surface area of the unit sphere in $\mathbb R^n$. For $z\ne0$ put

$$
\Phi_n(z)=\begin{cases}
|z|^{2-n}/((n-2)s_{n-1}), &n\ne2,\\
-\log|z|/(2\pi), &n=2.
\end{cases}
$$

Let $\Omega\subseteq\mathbb R^n$ be open and $\rho\in C^2(\Omega;\mathbb R)\cap L^1(\Omega)$. Suppose $U(x)=\int_\Omega\Phi_n(x-y)\rho(y)\,dy$ is defined as a finite Lebesgue integral on $\Omega$. Fix $x_0\in\Omega$ and a smooth $\alpha:\Omega\to[0,1]$ supported in a compact subset of $\Omega$ and equal to one in a neighborhood of $x_0$. Set

$$
U_{\rm near}(x)=\int_\Omega\Phi_n(x-y)\alpha(y)\rho(y)\,dy,\qquad
U_{\rm far}(x)=\int_\Omega\Phi_n(x-y)(1-\alpha(y))\rho(y)\,dy.
$$

One has $U=U_{\rm near}+U_{\rm far}$. On a neighborhood of $x_0$, the two terms satisfy

$$
-\Delta U_{\rm near}=\rho,\qquad \Delta U_{\rm far}=0.
$$

Consequently $U$ is twice differentiable on $\Omega$ and $-\Delta U=\rho$ there.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): take the boundary of the unit ball.
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): in the Euclidean metric, $\Delta$ is the sum of the coordinate second derivatives.
- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Poisson equation for a compactly supported volume source](poisson-equation-for-a-compactly-supported-volume-source.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [The logarithm of the norm is harmonic on the punctured plane](../harmonic-on-nhd-log-norm-euclidean-space.md): for the logarithmic kernel away from its pole.
- [The Newtonian kernel is harmonic away from the origin](../harmonic-on-nhd-one-div-norm-pow-sub-two.md): for dimensions greater than two.

## Expansion

Attach the uniform bounds away from the pole that permit the two spatial derivatives to pass through the far-source integral in Driver’s proof of Theorem 43.9, (43.16), p. 903.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=125), UC San Diego lecture notes, June 9, 2003, Chapter 43, Theorem 43.9 (statement) and the cutoff argument of its proof, (43.14)–(43.16), p. 903; Notation 43.3, (43.4)–(43.5), p. 898.
