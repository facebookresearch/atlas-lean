# The hom-set comparison for a colimit

Let $C$ have morphisms in universe $v$. Suppose $F:I\to C$ has a colimit and the category of $v$-small types has limits of shape $I^{\mathrm{op}}$. For each $A\in C$ there is an isomorphism from $\operatorname{Hom}_C(\operatorname{colim} F,A)$ to the limit over $I^{\mathrm{op}}$ of $i\mapsto\operatorname{Hom}_C(F(i),A)$, whose transition maps act by precomposition.

Source: Mathlib, [`CategoryTheory.Limits.colimitHomIsoLimitYoneda`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IndYoneda.lean#L64 "CategoryTheory.Limits.colimitHomIsoLimitYoneda").
