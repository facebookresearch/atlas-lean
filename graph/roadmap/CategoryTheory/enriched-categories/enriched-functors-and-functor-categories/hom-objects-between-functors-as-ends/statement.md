# Hom-objects between functors as ends: definition

Let $J$ be a category and let the ordinary category $C$ be compatibly enriched over a monoidal category $V$. Write $H(X,Y)$ for the hom-object in $V$ from $X$ to $Y$. For functors $F,G:J\to C$, form the bifunctor on $J^{\mathrm{op}}\times J$ given by $(i,j)\mapsto H(F(i),G(j))$. If its end exists, that end is the enriched hom-object from $F$ to $G$: it is universal among objects with a family of maps to the diagonal terms compatible with all arrows of $J$.

Source: Mathlib, [`CategoryTheory.Enriched.FunctorCategory.enrichedHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L60 "CategoryTheory.Enriched.FunctorCategory.enrichedHom").
