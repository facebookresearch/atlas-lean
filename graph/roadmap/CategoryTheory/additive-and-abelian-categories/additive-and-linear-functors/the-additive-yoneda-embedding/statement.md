# The additive Yoneda embedding: definition

For a preadditive category $C$, additive Yoneda is the functor from $C$ to the category of abelian-group-valued presheaves on $C$ sending $Y$ to $X\mapsto\operatorname{Hom}(X,Y)$. The presheaf acts by precomposition; an arrow $Y\to Z$ acts by postcomposition, component by component. The groups are in the hom universe of $C$.

Source: Mathlib, [`CategoryTheory.preadditiveYoneda`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Yoneda/Basic.lean#L56 "CategoryTheory.preadditiveYoneda").
