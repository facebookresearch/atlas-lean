# Independence of the enclosing set in the Newtonian Hessian formula

Let $n\ge2$ and let $v_n$ be the volume of the unit ball in $\mathbb R^n$. For $z\ne0$ use the kernel of the negative Laplacian,

$$
\Gamma(z)=\begin{cases}
 -(2\pi)^{-1}\log |z|,&n=2,\\
 |z|^{2-n}/[n(n-2)v_n],&n\ge3.
\end{cases}
$$

Let $f\in C_c^\infty(\mathbb R^n;\mathbb R)$, let $x\in\mathbb R^n$ and fix coordinate indices $i,j$. For a bounded smooth open set $V$ containing $\operatorname{supp} f$, define

$$
Q_{ij}(V;x)=
\int_V (\partial_i\partial_j\Gamma)(x-y)\,[f(y)-f(x)]\,dy
-\int_{\partial V} f(x)(\partial_i\Gamma)(x-y)\,\nu_j(y)\,dS(y),
$$

where $\nu$ points out of $V$. Enlarging the enclosing set from $\Omega$ to $\Omega'\supset\Omega$ leaves the combined expression unchanged: $Q_{ij}(\Omega';x)=Q_{ij}(\Omega;x)$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/hessian-matrix/hessian-matrix.md)
- [Domain with `Cᵏ` boundary](../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Second derivatives of a Newtonian potential by subtraction of the source value](second-derivatives-by-subtraction-of-the-source-value.md): the volume and boundary terms whose change is compared.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): split the volume integral into the original region and the added shell.

## Expansion

Attach the divergence-theorem calculation on the region between the enclosing boundaries that cancels the change in the volume term in Hunter §2.7.1, pp. 38–39.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=43), UC Davis lecture notes, revised June 18, 2014, §2.6, (2.12), p. 33; §2.7.1, calculation after the proof of Theorem 2.26, pp. 38–39, comparing the right-hand side of (2.25) for nested enclosing sets.
