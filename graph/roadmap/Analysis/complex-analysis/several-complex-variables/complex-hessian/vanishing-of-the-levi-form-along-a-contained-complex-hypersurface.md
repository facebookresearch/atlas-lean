# Vanishing of the Levi form along a contained complex hypersurface

Suppose that a smooth real hypersurface $M\subseteq\mathbb C^n$ contains a smooth complex hypersurface $X$: near each of its points, $X$ is the zero set of a holomorphic function with nonzero differential. At every $p\in X$ the Levi form of $M$ is identically zero on its complex tangent space $T^{1,0}_pM$. The conclusion concerns the points of $X$, not necessarily the rest of $M$.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): a smooth real defining function for either local side of $M$ has nonzero differential on the hypersurface.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the nonzero differential defining $X$ is taken over the complex scalars.
- [Complex Hessian](complex-hessian.md): for a real local defining function $r$ of $M$, its Levi form is the mixed complex Hessian restricted to vectors satisfying $\sum_j r_{z_j}(p)v_j=0$.

## Proof depends on

- [Surjective differential gives a submersion between finite-dimensional manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/submersions/submersion-at-of-surjective-mfderiv.md): apply this over $\mathbb C$ to a local holomorphic defining function for $X$. Its nonzero complex-linear differential onto a one-dimensional target is surjective. In holomorphic submersion charts centered at the point and its image, the zero fiber is $w=0$.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): after rotating $w$ so that $T_0M=\{\operatorname{Im}w=0\}$, a real defining function has nonzero derivative in the $\operatorname{Im}w$ direction. Solving for this coordinate gives the smooth graph $\operatorname{Im}w=\rho(z,\bar z,\operatorname{Re}w)$ with $d\rho(0)=0$.
- [Real Hessian](real-hessian.md): containment gives $\rho(z,\bar z,0)=0$. In the resulting defining equation the pure tangential second derivatives in the real and imaginary $z$-coordinates vanish at the origin, hence so do all mixed complex tangential entries.

## Expansion

Attach invariance of the restricted Levi form’s vanishing under a local biholomorphism carrying the chosen side to its image (Lebl, Theorem 2.3.8, p. 72).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=197), v4.5 (December 9, 2026), §6.8, Example 6.8.1, printed p. 197, including the adapted coordinates and divisibility of the graphing function by the real part of the last coordinate. For straightening see [Theorem 1.3.8, p. 32](https://www.jirka.org/scv/scv.pdf#page=32); for tangential restriction and invariance see [Definition 2.3.5, p. 66](https://www.jirka.org/scv/scv.pdf#page=66) and [Theorem 2.3.8, p. 72](https://www.jirka.org/scv/scv.pdf#page=72).
