# Unit Newtonian flux through a centered sphere

Let $n\ge 3$ be an integer, let $v_n$ be the volume of the Euclidean unit ball, and set $G(z)=|z|^{2-n}/[n(2-n)v_n]$ for $z\ne0$. For $x\in\mathbb R^n$ and $R>0$, let $B_R(x)=\{y\in\mathbb R^n:|x-y|<R\}$. On its boundary write $\nu(y)=(y-x)/R$ for the outward unit normal, $\nu_i(y)$ for its $i$th coordinate, and $dS$ for surface measure. Then

$$
-\int_{\partial B_R(x)}\sum_{i=1}^n (\partial_i G)(x-y)\,\nu_i(y)\,dS(y)=1.
$$

Each $\partial_i G$ acts on the argument of $G$, not on the integration variable $y$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Is Outward Unit Normal](../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- J. Hulshof, *Elliptic and Parabolic Equations*, Vrije Universiteit Amsterdam lecture notes (PDF compiled 7 October 2007), [§1, Notation 1.2, p. 2](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=2), and [§3, proof of Theorem 3.4, pp. 19–20](https://www.math.vu.nl/~jhulshof/NOTES/ellpar.pdf#page=19), evaluation of the sphere flux.
