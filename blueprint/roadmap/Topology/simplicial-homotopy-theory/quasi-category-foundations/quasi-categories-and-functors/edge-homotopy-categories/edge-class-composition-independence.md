---
declaration: lemma
---

# Composition triangles give a well-defined edge homotopy class

Let $V$ be a two-truncated quasi-category. Suppose $(f_1,g_1,h_1)$ and
$(f_2,g_2,h_2)$ have composition triangles with the same three vertices.
If $f_1\sim_L f_2$ and $g_1\sim_L g_2$, then $h_1\sim_L h_2$. The homotopy class of
the long edge depends only on the classes of the two consecutive edges.

## Proof sketch

Apply tetrahedral completion to the given composition triangles and
the triangles witnessing the two input homotopies. The resulting triangle
witnesses a homotopy of their long edges.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.Edge.CompStruct.comp_unique, source lines 258–283.
