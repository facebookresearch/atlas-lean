# The additive Yoneda embedding

For a preadditive category $C$, additive Yoneda is the functor from $C$ to the category of abelian-group-valued presheaves on $C$ sending $Y$ to $X\mapsto\operatorname{Hom}(X,Y)$. The presheaf acts by precomposition; an arrow $Y\to Z$ acts by postcomposition, component by component. The groups are in the hom universe of $C$.

## Idea

The identity of $Y$ is an element of the group at $Y$. Postcomposing it recovers the original arrow, even though the construction is described entirely in terms of presheaves.

## Statements

- [The additive Yoneda embedding: definition](statement.md) — `CategoryTheory.preadditiveYoneda`.

## In Mathlib

- [Limit preservation of an abelian-group-valued representable (`preservesLimits_preadditiveYoneda_obj`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Yoneda/Limits.lean#L46 "CategoryTheory.preservesLimits_preadditiveYoneda_obj")
