# Testing linear disjointness on products of two bases

Let $F\subseteq A,B\subseteq E$ be fields. Choose an $F$-basis $(u_i)_{i\in I}$ of $A$ and an $F$-basis $(v_j)_{j\in J}$ of $B$. If the products $u_i v_j$ indexed by $I\times J$ are linearly independent over $F$ in $E$, then $A$ and $B$ are linearly disjoint over $F$ in $E$. One chosen basis of each field suffices. There is no requirement that these products span $E$, and no degree bound is assumed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.of_basis_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L347 "IntermediateField.LinearDisjoint.of_basis_mul").
