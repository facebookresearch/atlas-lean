# Maps from a representable into a presheaf colimit

Let $C$ have objects in universe $u$ and morphisms in universe $v$, and let $F$ be a $J$-diagram of presheaves of $v$-small types on $C$. Assume types in universes $v$ and $\max(u,v)$ admit $J$-shaped colimits. Writing $yX$ for the representable presheaf of $X$, there is an isomorphism, natural in $X$, between $\operatorname{Hom}(yX,\operatorname{colim}_j F_j)$ and $\operatorname{colim}_j\operatorname{Hom}(yX,F_j)$.

## Idea

Yoneda identifies a map from $yX$ with one section over $X$. Presheaf colimits are computed at each test object, so the two sides describe sections of the same pointwise colimit.

## Statements

- [The Yoneda colimit isomorphism](the-yoneda-colimit-isomorphism.md) — `CategoryTheory.yonedaYonedaColimit`.

## In Mathlib

- [Relative comparison for a family of presheaves over a fixed presheaf — `CategoryTheory.CostructuredArrow.toOverCompYonedaColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Presheaf/Colimit.lean#L42 "CategoryTheory.CostructuredArrow.toOverCompYonedaColimit")
