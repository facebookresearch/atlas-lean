# A limit cone for the tower of partial replacements

Let $C$ have countable products. Given two sequences $(M_n)$ and $(N_n)$ of objects and arrows $f_n:M_n\to N_n$, form the tower whose stage $m$ is the product with factor $M_n$ for $n<m$ and $N_n$ otherwise. The map from stage $m+1$ to stage $m$ acts by $f_m$ in coordinate $m$ and by identities elsewhere. The cone with vertex $\prod_n M_n$, projecting to stage $m$ by the identities for $n<m$ and the $f_n$ for $n\ge m$, is a limit cone.

Source: Mathlib, [`CategoryTheory.Limits.SequentialProduct.isLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/SequentialProduct.lean#L166 "CategoryTheory.Limits.SequentialProduct.isLimit").
