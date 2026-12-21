# Presenting the target with a fixed source

Fix a class $P$ of arrows in a category $C$ and a size universe. An arrow $f:X\to Y$ belongs to its ind-class if there is a filtered category $J$ small in that universe, a diagram $D:J\to C$, a cone with vertex $X$ and legs $t_j$, and a colimit cocone with vertex $Y$ and legs $s_j$, such that every $t_j$ belongs to $P$ and $s_j\circ t_j=f$ for every $j$.

Source: Mathlib, [`CategoryTheory.MorphismProperty.ind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Ind.lean#L61 "CategoryTheory.MorphismProperty.ind").
