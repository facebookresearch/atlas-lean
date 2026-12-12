# Norm is preserved by linearly disjoint base change

Let $E/F$ have finite degree and let $A$ and $B$ be intermediate fields, linearly disjoint over $F$, whose compositum is $E$. With $\iota_{B,E}:B\hookrightarrow E$ and $\iota_{F,A}:F\hookrightarrow A$ the inclusions, every $x\in B$ satisfies

$$\operatorname{N}_{E/A}(\iota_{B,E}(x))=\iota_{F,A}\bigl(\operatorname{N}_{B/F}(x)\bigr).$$

The norm on the left is taken down to $A$, not down to $F$. The element may be zero, and neither field extension is required to be separable.

## Related results

- [Norm of an element of an algebra](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/algebra-norm.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IntermediateField.LinearDisjoint.norm_algebraMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/LinearDisjoint.lean#L753 "IntermediateField.LinearDisjoint.norm_algebraMap").
