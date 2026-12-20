# Existence of a colimit over a fixed object

Fix an object $X$ of a category $C$. The slice $C/X$ has arrows to $X$ as objects and commuting triangles over $X$ as morphisms. For any diagram $F$ in $C/X$, if the diagram obtained by forgetting the arrows to $X$ has a colimit in $C$, then $F$ has a colimit in $C/X$.

Source: Mathlib, [`CategoryTheory.Over.hasColimit_of_hasColimit_comp_forget`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Over.lean#L38 "CategoryTheory.Over.hasColimit_of_hasColimit_comp_forget").
