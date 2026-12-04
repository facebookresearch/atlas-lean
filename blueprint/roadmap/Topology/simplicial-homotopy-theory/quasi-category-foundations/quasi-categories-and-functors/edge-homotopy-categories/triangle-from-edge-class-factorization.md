---
declaration: def
---

# A factorization of edge classes supplies a triangle

Let $V$ be a two-truncated quasi-category, with edges $f:x\to y$,
$g:y\to z$ and $h:x\to z$. An equality $[g]\circ[f]=[h]$ in $h_2V$ supplies a
choice of composition triangle with the prescribed three edges $(f,g,h)$,
including the long edge $h$.

## Proof sketch

Compare the chosen composite edge with $h$ using the equality of
quotient classes. The resulting edge homotopy and a tetrahedral completion
give a triangle whose long edge is exactly $h$.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac, source lines 380–392.
