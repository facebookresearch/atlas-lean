# A local biholomorphism preserving the interior preserves Levi inertia

Let $U,U'\subseteq\mathbb C^n$ be open sets with smooth boundaries, $p\in\partial U$ and $q\in\partial U'$. Suppose $f:V\to V'$ is a holomorphic bijection with holomorphic inverse between open neighborhoods of $p$ and $q$, with $f(p)=q$ and $f(U\cap V)=U'\cap V'$. Then the boundary Levi forms at $p$ and $q$ have the same inertia. In particular, Levi pseudoconvexity and strong pseudoconvexity at these points are preserved in both directions.

## Depends on

- [Levi form on the complex tangent of an oriented boundary](oriented-boundary-levi-form.md)
- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The inertia does not depend on the defining function for the chosen side](defining-function-invariance.md): one may use the target defining function and its pullback.
- [Complex Hessian of a defining function under a biholomorphic change](complex-hessian-pullback.md): the pullback form is the conjugate-transpose congruence on the corresponding tangent spaces.
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md) and [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the map takes relative frontiers in the two open neighborhoods to one another, so the pulled-back defining function cuts out the correct boundary and side.

## Expansion

Attach the isomorphism of the type $(1,0)$ tangent spaces under the differential (Proposition 2.3.2, p. 65) and the complex Hermitian inertia law on those subspaces used in Theorem 2.3.8, p. 72.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, Theorem 2.3.8 and Figure 2.8, p. 72, with Proposition 2.3.2, p. 65. See also Definition 1.4.1, p. 32, for biholomorphy.
