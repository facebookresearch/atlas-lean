---
declaration: instance
---

# The edge homotopy category

For a two-truncated quasi-category $V$, the edge homotopy category $h_2V$
has object type $O_2(V)$ and morphisms given by the quotients of parallel edges
by $\sim_L$. Its identity at $\widehat x$ is $[s_0x]$. Given a composition triangle
for $(f,g,h)$, the composite is $[g]\circ[f]=[h]$. The structure includes both
identity laws and associativity, with the stated morphisms, identities and composition.

## Proof sketch

Choose a completion triangle for each pair of consecutive edges and
compose quotient classes using its long edge. Composition independence makes
this well defined. Degenerate triangles give the identity laws, and tetrahedral
completion gives associativity.

## Sources

- Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean), SSet.Truncated.instCategoryHomotopyCategory₂, source lines 397–422.
