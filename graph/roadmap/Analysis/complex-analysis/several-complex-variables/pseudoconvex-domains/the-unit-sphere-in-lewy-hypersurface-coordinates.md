# The unit sphere in Lewy hypersurface coordinates

Let $n\ge2$ be an integer. Write $Z=(Z',Z_n)\in\mathbb C^{n-1}\times\mathbb C$. On $Z_n\ne1$ set

$$z=\frac{Z'}{1-Z_n},\qquad w=i\frac{1+Z_n}{1-Z_n}.$$

This gives holomorphic coordinates with range $w\ne-i$. The unit sphere, minus the point $(0,1)$, maps onto the hypersurface $\operatorname{Im}w=\|z\|^2$; the opposite point $(0,-1)$ maps to the origin. The open unit ball maps onto the side $\operatorname{Im}w>\|z\|^2$. Indeed, the signed defining functions satisfy

$$\|z\|^2-\operatorname{Im}w=\frac{\|Z\|^2-1}{|1-Z_n|^2}.$$

For the defining function $r(z,w)=\|z\|^2-\operatorname{Im}w$, the complex tangent vectors at the origin have the form $(v,0)$. There the Levi form (the complex Hessian restricted to those vectors) is $v\mapsto\sum_{k=1}^{n-1}|v_k|^2$, so its matrix is the $(n-1)\times(n-1)$ identity and the boundary is strongly pseudoconvex at that point.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the ball has radius one for the complex Euclidean norm, whose square is the sum of the squared moduli of the coordinates.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic coordinates give a bijection for which both the map and its inverse are complex differentiable on their open domains.
- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): the defining function vanishes on the hypersurface, has nonzero differential there; the negative sign inside the ball follows Lebl’s convention.
- [Complex Hessian](../complex-hessian/complex-hessian.md): restrict the Hermitian form of mixed complex derivatives of the defining function to the kernel of its complex differential. Strong pseudoconvexity at the point means this restriction is positive definite.

## Proof depends on

- [A Möbius map from the unit disk onto the upper half-plane](../../geometric-function-theory/bij-on-cayley-ball-upper-half-plane.md): the last coordinate is the one-variable disk map with its input negated. Multiplication by $1-\overline{Z_n}$ gives $\operatorname{Im}w=(1-|Z_n|^2)/|1-Z_n|^2$. Subtracting this from the sum of the transformed squared moduli gives the displayed identity. To check surjectivity use $Z_n=(w-i)/(w+i)$ and $Z'=2iz/(w+i)$ on $w\ne-i$. Both maps have nonvanishing denominators there and on their respective source charts.

## Expansion

Attach complex differentiability of the coordinate change on $Z_n\ne1$ and of its explicit inverse on $w\ne-i$ (quotients with nonvanishing denominators), the biholomorphism whose proof is posed as an exercise in Exercise 2.3.11, p. 70.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=69), version 4.5 (December 9, 2026), §2.3, Example 2.3.7 and Figure 2.7, printed pp. 69–70. The chart bijection is asserted in the example; its proof is posed as an exercise in Exercise 2.3.11 on p. 70. For the tangential Levi test see Definition 2.3.5 on pp. 66–67 and the graph-coordinate computation on p. 69.
- Pinned Mathlib: [differentiability of the reciprocal of a nonvanishing function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Mul.lean#L750-L758) and [squared complex norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L161-L166).
