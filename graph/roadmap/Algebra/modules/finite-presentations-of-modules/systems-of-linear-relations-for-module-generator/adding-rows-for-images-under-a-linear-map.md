# Adding rows for images under a linear map

Let $f:M_1\to M_2$ be linear between left modules over a ring $A$. Fix a presentation of $M_2$ on generators $G$ and relations $J$, a family $(x_i)_{i\in I}$ in $M_1$, and for each $i$ a formal finite linear combination of $G$ representing $f(x_i)$. The resulting system keeps $G$ and indexes its relations by the disjoint union of $J$ and $I$. A row tagged by $J$ is the old relation; a row tagged by $i\in I$ is the chosen lift of $f(x_i)$. Defining these rows does not require that the $x_i$ generate $M_1$.

Source: Mathlib, [`Module.Presentation.cokernelRelations`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Presentation/Cokernel.lean#L74 "Module.Presentation.cokernelRelations").
