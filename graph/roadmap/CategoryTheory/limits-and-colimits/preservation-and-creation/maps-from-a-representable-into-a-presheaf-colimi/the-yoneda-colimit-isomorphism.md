# The Yoneda colimit isomorphism

Let $C$ have objects in universe $u$ and morphisms in universe $v$. Let $F$ be a diagram indexed by a category $J$ of presheaves of $v$-small types on $C$, and write $F_j$ for its value at $j$. Assume types in universes $v$ and $\max(u,v)$ admit $J$-shaped colimits. For each $X$ in $C$, put $yX=\operatorname{Hom}_C(-,X)$. There is an isomorphism, natural in $X$, between $\operatorname{Hom}(yX,\operatorname{colim}_j F_j)$ and $\operatorname{colim}_j\operatorname{Hom}(yX,F_j)$.

Source: Mathlib, [`CategoryTheory.yonedaYonedaColimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Yoneda.lean#L45 "CategoryTheory.yonedaYonedaColimit").
