# Vanishing of the Levi form along a contained complex hypersurface

Suppose that a smooth real hypersurface $M\subseteq\mathbb C^n$ contains a smooth complex hypersurface $X$: near each of its points, $X$ is the zero set of a holomorphic function with nonzero differential. At every $p\in X$ the Levi form of $M$ is identically zero on its complex tangent space $T^{1,0}_pM$. The conclusion concerns the points of $X$, not necessarily the rest of $M$.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): a smooth real defining function for either local side of $M$ has nonzero differential on the hypersurface.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the nonzero differential defining $X$ is taken over the complex scalars.
- [Complex Hessian](complex-hessian.md): for a real local defining function $r$ of $M$, its Levi form is the mixed complex Hessian restricted to vectors satisfying $\sum_j r_{z_j}(p)v_j=0$.

## Proof depends on

- [Regular level sets are locally graphs](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md): after $X$ is straightened to $w=0$, rotate $w$ so that $M$ is tangent to $\operatorname{Im}w=0$. The real graph step writes $M$ in the form $\operatorname{Im}w=\rho(z,\bar z,\operatorname{Re}w)$. The real level-set statement is not the biholomorphic straightening of $X$.
- [Real Hessian](real-hessian.md): containment gives $\rho(z,\bar z,0)=0$. In the resulting defining equation the pure tangential second derivatives in the real and imaginary $z$-coordinates vanish at the origin, hence so do all mixed complex tangential entries.

## Expansion

Attach the holomorphic implicit function theorem that straightens $X$ (Theorem 1.3.8, p. 32) and the invariance of vanishing of the restricted Levi form under the resulting biholomorphic coordinate change (Theorem 2.3.8, p. 72).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.1, printed p. 197, including the adapted coordinates and divisibility of the graphing function by the real part of the last coordinate. For straightening see [Theorem 1.3.8, p. 32](https://www.jirka.org/scv/scv.pdf#page=32); for tangential restriction and invariance see [Definition 2.3.5, p. 66](https://www.jirka.org/scv/scv.pdf#page=66) and [Theorem 2.3.8, p. 72](https://www.jirka.org/scv/scv.pdf#page=72).
