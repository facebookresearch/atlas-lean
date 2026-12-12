# A tensor product domain admits a common field with linearly disjoint images

Let $A/F$ and $B/F$ be field extensions. If $A\otimes_F B$ is an integral domain, then there exist an extension field $K/F$ and $F$-embeddings $i:A\to K$, $j:B\to K$ for which $i(A)$ and $j(B)$ are linearly disjoint over $F$.

Both the field and the embeddings are part of the conclusion; no common ambient field is prescribed. If $A$ and $B$ live in universes $v$ and $w$, the witness $K$ can be taken in universe $\max(v,w)$.

## Sources

- Zoé Chatzidakis, [*Preliminaries on Fields*](https://www.math.ens.psl.eu/~zchatzid/papiers/3Fields.pdf), PDF of 1 July 2011, §1.2(1)–(2), p. 2, for the meaning of linear disjointness of subfields in a specified algebraically closed overfield, not for the existence of the embeddings in this statement.
- MIT OpenCourseWare, [*18.786 supplement: linear disjointness*](https://ocw.mit.edu/courses/18-786-topics-in-algebraic-number-theory-spring-2006/71920b7394a2e578905f4f7e950384b9_lindisj.pdf), spring 2006, revised PDF of 7 July 2006, first mathematical paragraph, p. 1, for the domain-to-field implication and the compositum description for **finite** extensions. The arbitrary-extension existence result is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.exists_field_of_isDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L655 "IntermediateField.LinearDisjoint.exists_field_of_isDomain").
