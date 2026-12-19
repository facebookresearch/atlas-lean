# Holomorphic maps preserve the two hypersurface tangent types

Let $M\subset U\subseteq\mathbb C^n$ and $M'\subset\mathbb C^m$ be smooth real hypersurfaces, with $U$ open, and let $f:U\to\mathbb C^m$ be holomorphic with $f(M)\subseteq M'$. For $p\in M$, write $D_{\mathbb C}f(p)$ for the complex-linear extension of the **real** differential to the complexified real tangent spaces. For $\tau=(1,0)$ or $(0,1)$, let $T_p^\tau M$ be the intersection of $\mathbb C T_pM$ with the ambient span of the $\partial/\partial z_j$ or the $\partial/\partial\bar z_j$, respectively. Then

$$D_{\mathbb C}f(p)(T_p^\tau M)\subseteq T_{f(p)}^\tau M'\qquad (\tau=(1,0),(0,1)).$$

If $m=n$ and $f$ is a biholomorphism onto an open set, then $f(M)$ is a smooth real hypersurface and $D_{\mathbb C}f(p)$ is invertible. Its restrictions give complex-linear isomorphisms from $T_p^\tau M$ onto $T_{f(p)}^\tau f(M)$ for both types. The target in this equality is the image hypersurface.

## Depends on

- [Local defining function](../../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): locally the hypersurface is the zero set of a smooth real function $r$ with $dr_p\ne0$. No choice of an interior side is required.
- [Differential of a smooth map at a point, acting on derivations](../../../../Geometry/differential-geometry/differentiable-manifolds/tangent-spaces-and-point-derivations/differential-smooth-map.md): here $T_pM$ is real, $\mathbb C T_pM=T_pM\otimes_{\mathbb R}\mathbb C$, and $D_{\mathbb C}f(p)$ is obtained by extending $D_{\mathbb R}f(p)$ complex-linearly.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the barred coordinate directions act as Wirtinger derivatives; their conjugates give the unbarred directions.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy gives a complex-linear differential at each point. Biholomorphy also requires a holomorphic inverse.

## Proof depends on

- [Cont Diff On of differentiable On of is Open](../holomorphic-functions-of-several-variables-are-a/cont-diff-on-of-differentiable-on-of-is.md): $f$ is smooth as a real map, as is its holomorphic inverse when one is assumed.
- [Bar Deriv Along eq zero of differentiable At](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): each holomorphic component has zero barred derivatives; by conjugation its conjugate has zero unbarred derivatives. Thus the complexified real differential preserves each ambient type.
- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for a target defining function $r'$, the pullback $r'\circ f$ vanishes on $M$. Hence $dr'_{f(p)}(D_{\mathbb R}f(p)v)=0$ for $v\in T_pM$. Complexify and intersect with each ambient type. For a biholomorphism, $r\circ f^{-1}$ defines $f(M)$ locally, and the differentials of $f$ and $f^{-1}$ are inverse. Applying the inclusions to both maps gives the two equalities for $f(M)$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=65), v4.5 (December 9, 2026), §2.3, Proposition 2.3.2 and proof, printed p. 65. The ambient type spaces and their intersections with the complexified tangent are defined on [pp. 62–64](https://www.jirka.org/scv/scv.pdf#page=63). The proof uses Proposition 2.3.1, p. 63, for the ambient types and [§2.2, Proposition 2.2.6, p. 58](https://www.jirka.org/scv/scv.pdf#page=58), for real tangency. Proposition 2.3.2 includes the biholomorphic image and isomorphism assertions. The ambient statement is Proposition 2.3.1; its proof by a change of basis is assigned in Exercise 2.3.1, p. 63.
- Pinned Mathlib: [restriction of the derivative to real scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/RestrictScalars.lean#L54-L56) and [the chain rule for manifold differentials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1241-L1244).
