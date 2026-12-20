# Restricting scalars on presheaves and sheaves

Let $R$ and $S$ be presheaves of rings on a category and let $\alpha:R\to S$ be a morphism of ring presheaves. Restriction of scalars makes each $S$-module presheaf $M$ an $R$-module presheaf: on an object $U$, a scalar $r\in R(U)$ acts through $\alpha_U(r)\in S(U)$. On a site, a morphism of sheaves of rings gives the corresponding functor on module sheaves. In both cases the underlying additive presheaf and its maps are unchanged.

## Idea

Because neither the sections nor their restrictions change, a compatible family has exactly the same gluings before and after changing scalars. No sheafification step is needed.

## Statements

- [Restriction of scalars for module presheaves — definition](statement.md) (`PresheafOfModules.restrictScalars`)

## In Mathlib

- [Change sheaf coefficients without changing the underlying sheaf of groups](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean#L34 "SheafOfModules.restrictScalars")
