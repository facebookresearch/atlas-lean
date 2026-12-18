# The full embedding count characterizes a finite separable extension

Let $E/F$ be a finite field extension and $\Omega$ an algebraic closure of $F$. There are $[E:F]$ distinct $F$-embeddings of $E$ into $\Omega$ if and only if $E/F$ is separable.

## Remarks

Mathlib states the equality using the separable degree. Its [count in an algebraically closed target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SeparableDegree.lean#L235 "Field.finSepDegree_eq_of_isAlgClosed") identifies that number with the number of base-field embeddings into the given algebraic closure.

## Sources

- The Stacks Project, *Fields*, [Lemma 9.12.11, equality criterion](https://stacks.math.columbia.edu/tag/09HA), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- Pinned Mathlib: [Field.finSepDegree_eq_finrank_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SeparableDegree.lean#L777 "Field.finSepDegree_eq_finrank_iff").
