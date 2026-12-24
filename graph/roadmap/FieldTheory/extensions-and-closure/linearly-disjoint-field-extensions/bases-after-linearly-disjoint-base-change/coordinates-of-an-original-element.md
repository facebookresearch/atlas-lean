# Coordinates of an original element in the extended basis

Let $F\subseteq A,B\subseteq E$ be fields. Suppose $A$ and $B$ are linearly disjoint over $F$ and generate $E$ as an $F$-algebra. Choose an $F$-basis $(v_j)_{j\in J}$ of $B$ and use its images as an $A$-basis of $E$. For $x\in B$ and $j\in J$, let $c_j\in F$ be the coordinate of $x$ in its original basis and let $d_j\in A$ be the coordinate of its image in the extended basis. Then

$$\iota_{A,E}(d_j)=\iota_{F,E}(c_j),$$

where the two maps are the indicated field inclusions. The coordinate comparison concerns an element from $B$, not an arbitrary element of $E$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.algebraMap_basisOfBasisRight_repr_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L280 "IntermediateField.LinearDisjoint.algebraMap_basisOfBasisRight_repr_apply").
