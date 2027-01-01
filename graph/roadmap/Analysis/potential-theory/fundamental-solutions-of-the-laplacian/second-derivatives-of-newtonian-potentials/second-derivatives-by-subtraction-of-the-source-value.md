# Second derivatives of a Newtonian potential by subtraction of the source value

Let $\Omega$ be a bounded open subset of $\mathbb R^n$, $n\ge 2$. Let $f\in L^\infty(\Omega)$ satisfy the following local Dini condition: for each open $U$ with compact closure in $\Omega$, there is a nonnegative measurable function $m$ on the positive radii such that

$$
|f(y)-f(z)|\le m(|y-z|)\quad(y,z\in U,\ y\ne z),\qquad
\int_0^R \frac{m(r)}{r}\,dr<\infty\quad(R>0).
$$

Write $v_n$ for the volume of the unit ball. With the sign convention for $\Delta$ (not $-\Delta$), the kernel and potential are

$$
G(z)=\begin{cases}
\log|z|/(2\pi), & n=2,\\
|z|^{2-n}/[n(2-n)v_n], & n>2
\end{cases}\quad(z\ne 0),
\qquad w(x)=\int_\Omega G(x-y)f(y)\,dy.
$$

Then $w\in C^2(\Omega)$ and $\Delta w=f$ in $\Omega$. Extend $f$ by zero outside $\Omega$. For $x\in\Omega$, $1\le i,j\le n$, and any bounded open set $V$ containing $\Omega$ with smooth boundary and outward unit normal $\nu$, one has

$$
\partial_i\partial_j w(x)=
\int_V (\partial_i\partial_jG)(x-y)\,[f(y)-f(x)]\,dy
-f(x)\int_{\partial V}(\partial_iG)(x-y)\,\nu_j(y)\,dS(y).
$$

Here the derivatives of $G$ are taken in its argument; the volume integral converges with the displayed subtraction.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): bounded sets lie in some ball.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): here $p=\infty$.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): here the Euclidean Laplacian.
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on


- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): along coordinate lines in the cutoff argument.
- [The logarithm of the norm is harmonic on the punctured plane](../harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [First derivatives of a Newtonian volume potential](newtonian-first-derivative.md)
- [Boundary term for a cutoff Newtonian derivative](cutoff-derivative-boundary-identity.md)
- [Dini bound for the local error in a cutoff derivative](dini-bound-for-cutoff-error.md)
- [Unit Newtonian flux through a centered sphere](newtonian-flux-through-centered-sphere.md)

## Expansion

For $n\ge3$, attach the separate uniform approximation estimate for the cutoff first derivatives, with error bounded by $2\varepsilon\|f\|_{L^\infty(\Omega)}$ in the proof of Theorem 3.4, pp. 18–19. For the planar logarithmic kernel, attach the first-derivative formula, the uniform cutoff approximation estimate, the cutoff integration-by-parts identity, the Dini bound for the cutoff error, and the normal flux through a centered circle. Hulshof leaves the planar proof of Theorem 3.1 as an exercise and gives the proof of Theorem 3.4 for $n\ge3$.

## Sources

- J. Hulshof, *Elliptic and Parabolic Equations* (Vrije Universiteit Amsterdam, PDF compiled 7 October 2007), [§1, Notation 1.2](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=2) (unit ball volume); [§3, opening formulas](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=15), p. 15 (kernel and volume potential); [Definition 3.2](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=17), pp. 17–18 (local Dini condition); [Theorem 3.4](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=18), p. 18 and proof pp. 18–20 (the Hessian formula and the Poisson equation).
