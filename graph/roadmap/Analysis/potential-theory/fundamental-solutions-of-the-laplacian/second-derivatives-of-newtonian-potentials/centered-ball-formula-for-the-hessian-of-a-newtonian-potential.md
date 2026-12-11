# Centered-ball formula for the Hessian of a Newtonian potential

Let $n\ge2$ and let $v_n$ be the volume of the unit ball in $\mathbb R^n$. For $z\ne0$ use the kernel of the negative Laplacian,

$$
\Gamma(z)=\begin{cases}
 -(2\pi)^{-1}\log |z|,&n=2,\\
 |z|^{2-n}/[n(n-2)v_n],&n\ge3.
\end{cases}
$$

For $f\in C_c^\infty(\mathbb R^n;\mathbb R)$, its Newtonian potential is $u(x)=\int_{\mathbb R^n}\Gamma(x-y)f(y)\,dy$. Fix $x\in\mathbb R^n$ and choose any $R>0$ for which the ball $B_R(x)$ contains $\operatorname{supp} f$. For $i,j\in\{1,\ldots,n\}$,

$$
\partial_i\partial_j u(x)=
\int_{B_R(x)}(\partial_i\partial_j\Gamma)(x-y)\,[f(y)-f(x)]\,dy
-\frac{\delta_{ij}}{n}f(x),
$$

where $\delta_{ij}=1$ for $i=j$ and $0$ otherwise. The boundary coefficient is

$$
\int_{\partial B_R(x)} (\partial_i\Gamma)(x-y)\,\nu_j(y)\,dS(y)=\frac{\delta_{ij}}{n},\qquad \nu(y)=\frac{y-x}{R}.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/hessian-matrix/hessian-matrix.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Second derivatives of a Newtonian potential by subtraction of the source value](second-derivatives-by-subtraction-of-the-source-value.md)
- [Independence of the enclosing set in the Newtonian Hessian formula](independence-of-the-enclosing-set-in-the-hessian-formula.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Expansion

Attach the explicit first derivative (2.14), p. 33, and the surface-measure symmetries used to average the coordinate products in the proof of Hunter’s Corollary 2.27, p. 39.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=43), UC Davis lecture notes, revised June 18, 2014, §2.6, (2.12) and (2.14), p. 33; §2.7, (2.24), p. 36; §2.7.1, Corollary 2.27, (2.29), and the boundary-integral calculation in its proof, p. 39.
