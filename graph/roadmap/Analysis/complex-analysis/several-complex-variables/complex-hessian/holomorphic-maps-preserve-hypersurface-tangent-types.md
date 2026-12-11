# Holomorphic maps preserve the two hypersurface tangent types

Let $M\subset U\subseteq\mathbb C^n$ and $M'\subset\mathbb C^m$ be smooth real hypersurfaces, with $U$ open, and let $f:U\to\mathbb C^m$ be holomorphic with $f(M)\subseteq M'$. For $p\in M$, write $D_{\mathbb C}f(p)$ for the complex-linear extension of the **real** differential to the complexified real tangent spaces. For $\tau=(1,0)$ or $(0,1)$, let $T_p^\tau M$ be the intersection of $\mathbb C T_pM$ with the ambient span of the $\partial/\partial z_j$ or the $\partial/\partial\bar z_j$, respectively. Then

$$D_{\mathbb C}f(p)(T_p^\tau M)\subseteq T_{f(p)}^\tau M'\qquad (\tau=(1,0),(0,1)).$$

If $m=n$ and $f$ is a biholomorphism onto an open set, then $f(M)$ is a smooth real hypersurface and $D_{\mathbb C}f(p)$ is invertible. Its restrictions give complex-linear isomorphisms from $T_p^\tau M$ onto $T_{f(p)}^\tau f(M)$ for both types. The target in this equality is the image hypersurface.

## Depends on

- [Is Local Defining Function](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md): a smooth real hypersurface is locally a regular real level set; only local defining functions are needed.
- [Differential of a smooth map at a point, acting on derivations](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/differential-smooth-map.md): first take the differential as a map on real tangent vectors and then extend its scalars to the complex numbers.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the barred coordinate directions act as Wirtinger derivatives; their conjugates give the unbarred directions.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy gives a complex-linear differential at each point. Biholomorphy also requires a holomorphic inverse.

## Proof depends on

- [Every tangent vector is the velocity of a curve](../../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/exists-cont-mdiff-curve-mfderiv-eq.md): represent a real tangent vector by a curve in $M$. Its image curve lies in $M\prime$, so the ordinary chain rule gives real tangency after applying the differential. Scalar extension gives the inclusion of complexified tangent spaces.
- [Cont Diff On of differentiable On of is Open](../holomorphic-functions-of-several-variables-are-a/cont-diff-on-of-differentiable-on-of-is.md): a holomorphic map is smooth. Its real differential commutes with multiplication by $i$, so the complexified differential preserves the ambient holomorphic and antiholomorphic directions. Intersect with the tangency inclusion. For a biholomorphism the inverse is smooth and holomorphic too; applying the same inclusions to the inverse and using the chain rule gives equality for the image hypersurface.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=65), v4.5 (December 9, 2026), §2.3, Proposition 2.3.2 and proof, printed p. 65. The ambient type spaces and their intersections with the complexified tangent are defined on [pp. 62–64](https://www.jirka.org/scv/scv.pdf#page=63). The proof uses Proposition 2.3.1, p. 63, for the ambient types and [§2.2, Proposition 2.2.6, p. 58](https://www.jirka.org/scv/scv.pdf#page=58), for real tangency.
- Pinned Mathlib: [restriction of the derivative to real scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean#L54-L56) and [the chain rule for manifold differentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1241-L1244).
