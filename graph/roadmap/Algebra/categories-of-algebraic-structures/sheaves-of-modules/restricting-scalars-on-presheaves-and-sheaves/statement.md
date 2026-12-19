# Restriction of scalars for module presheaves — definition

Let $R$ and $S$ be presheaves of rings on the same category, and let $\alpha:R\to S$ be a natural transformation of ring maps. Restriction of scalars sends an $S$-module presheaf $M$ to the same additive presheaf, with $r\in R(U)$ acting on $M(U)$ through $\alpha_U(r)\in S(U)$ at each object $U$. It leaves the underlying maps of presheaves unchanged.

Source: Mathlib, [`PresheafOfModules.restrictScalars`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Presheaf/ChangeOfRings.lean#L50 "PresheafOfModules.restrictScalars").
