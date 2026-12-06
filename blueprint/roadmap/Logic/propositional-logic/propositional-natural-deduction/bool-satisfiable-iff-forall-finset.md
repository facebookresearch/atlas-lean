# Compactness

A set of propositions is satisfiable, with `⊥` false, iff each of its
finite subsets is.

## Remarks

The right side allows a different valuation for each finite subset. The left side requires one valuation satisfying every member of the original set. Both sides require falsum to be false. The reverse direction uses the finite context of any purported derivation of falsum, then obtains a model for the entire set. It is not an algorithm for finding such a valuation.

See [Satisfiability of a set](bool-satisfiable.md), [Model existence](bool-satisfiable-2.md).

## Sources

- [`Cslib.Logic.LegacyPL.boolSatisfiable_iff_forall_finset`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L298-L309), the exact formal statement and proof.
- D. van Dalen, *Logic and Structure*, 4th ed., corrected second printing (2008), §1.5, Exercise 8 (compactness, p. 48); the proof for arbitrary atom types and the designated falsum is the linked theorem.
