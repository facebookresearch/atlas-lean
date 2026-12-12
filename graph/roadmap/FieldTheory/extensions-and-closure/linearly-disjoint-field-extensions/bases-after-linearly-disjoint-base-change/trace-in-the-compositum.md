# Trace is preserved by linearly disjoint base change

Let $E/F$ be a finite field extension and let $A,B\subseteq E$ be intermediate fields that are linearly disjoint over $F$. Suppose their compositum is $E$. For every $x\in B$,

$$\operatorname{Tr}_{E/A}(\iota_{B,E}(x))=\iota_{F,A}\bigl(\operatorname{Tr}_{B/F}(x)\bigr),$$

where $\iota_{B,E}$ and $\iota_{F,A}$ denote the field inclusions. Both sides are in $A$. This comparison assumes neither separability nor normality.

## Related results

- [Trace of an element of a commutative algebra](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-trace.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.trace_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L743 "IntermediateField.LinearDisjoint.trace_algebraMap").
