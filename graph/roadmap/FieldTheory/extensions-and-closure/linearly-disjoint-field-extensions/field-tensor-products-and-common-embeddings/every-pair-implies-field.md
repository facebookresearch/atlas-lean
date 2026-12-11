# Linear disjointness for every common embedding pair forces the tensor product to be a field

Let $A$ and $B$ be field extensions of $F$. Assume that for each extension field $K/F$ and every pair of $F$-embeddings $i:A\to K$ and $j:B\to K$, the images $i(A)$ and $j(B)$ are linearly disjoint over $F$. Then $A\otimes_F B$ is a field.

In the universe-indexed formulation, if $A$ and $B$ lie in universes $v$ and $w$, it suffices to test overfields $K$ in universe $\max(v,w)$. The test ranges over all pairs into those overfields, not one chosen pair. There is no finiteness or algebraicity hypothesis.

## Sources

- MIT OpenCourseWare, [*18.786 supplement: linear disjointness*](https://ocw.mit.edu/courses/18-786-topics-in-algebraic-number-theory-spring-2006/71920b7394a2e578905f4f7e950384b9_lindisj.pdf), spring 2006, revised PDF of 7 July 2006, first mathematical paragraph, p. 1, for **finite** extensions and the identification with a compositum in any common overfield **starting from** a tensor product that is a field. The implication here runs in the opposite direction and is credited to the pinned theorem, not to the supplement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.isField_of_forall](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L668 "IntermediateField.LinearDisjoint.isField_of_forall").
