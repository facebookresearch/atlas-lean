# Second derivatives of a Newtonian potential by subtraction of the source value

Let $n\ge2$ and let $v_n$ be the volume of the unit ball in $\mathbb R^n$. For $z\ne0$ use the kernel of the negative Laplacian,

$$
\Gamma(z)=\begin{cases}
 -(2\pi)^{-1}\log |z|,&n=2,\\
 |z|^{2-n}/[n(n-2)v_n],&n\ge3.
\end{cases}
$$

For $f\in C_c^\infty(\mathbb R^n;\mathbb R)$, its Newtonian potential is $u(x)=\int_{\mathbb R^n}\Gamma(x-y)f(y)\,dy$. Let $\Omega$ be a smooth bounded open set containing $\operatorname{supp} f$. For $x\in\mathbb R^n$ and coordinate indices $i,j$, the Hessian entry of $u$ is

$$
\partial_i\partial_j u(x)=
\int_\Omega (\partial_i\partial_j\Gamma)(x-y)\,[f(y)-f(x)]\,dy
  -\int_{\partial\Omega} f(x)(\partial_i\Gamma)(x-y)\,\nu_j(y)\,dS(y).
$$

Here $\nu$ is the outward unit normal, and derivatives of $\Gamma$ are taken with respect to its argument before evaluation at $x-y$. Subtracting $f(x)$ makes the volume integrand integrable, so that integral is an ordinary Lebesgue integral.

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

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Attach the integration by parts on the punctured domain and the vanishing small-sphere boundary terms used to pass from (2.26)–(2.28) to Hunter’s (2.25), pp. 37–38.

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=43), UC Davis lecture notes, revised June 18, 2014, §2.6, (2.12), p. 33; §2.7, (2.24), p. 36; §2.7.1, Theorem 2.26, (2.25), p. 37, and proof (2.26)–(2.28), pp. 37–38.
