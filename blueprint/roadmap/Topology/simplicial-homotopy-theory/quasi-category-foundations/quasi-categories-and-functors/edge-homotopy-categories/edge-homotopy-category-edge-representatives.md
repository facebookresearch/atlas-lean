---
declaration: lemma
---

# Every edge-category morphism is represented by an edge

For a two-truncated quasi-category $V$ and vertices $x,y$, the map

$$
E_V(x,y)\longrightarrow\operatorname{Hom}_{h_2V}(\widehat x,\widehat y),
\qquad e\longmapsto[e]
$$

is surjective. Every morphism between these objects is represented by a single edge.

## Proof sketch

The quotient map from parallel edges to their equivalence classes is surjective.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.HomotopyCategory₂.homMk_surjective, source lines 333–345.
