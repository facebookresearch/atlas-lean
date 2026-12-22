# Self-enrichment by internal homs: definition

A closed monoidal category $V$ carries an enrichment over itself. Its hom-object from $X$ to $Y$ is the internal hom $[X,Y]$. Its identity map from the tensor unit represents the identity of $X$, and its composition map $[X,Y]\otimes[Y,Z]\to[X,Z]$ is internal composition, obtained by evaluating the two internal maps in succession.

Source: Mathlib, [`CategoryTheory.MonoidalClosed.enrichedCategorySelf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Enrichment.lean#L38 "CategoryTheory.MonoidalClosed.enrichedCategorySelf").
