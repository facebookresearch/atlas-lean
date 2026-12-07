# The natural numbers are a model of Q

The standard structure $\mathbb{N}$, with $0$, $S$, $+$ and $\cdot$ given their usual meanings, satisfies
every axiom of Robinson's arithmetic Q.

## Remarks

The quantifier is over sentences $\psi$ belonging to the seven-element axiom set: $\mathbb N\models\psi$ for each such $\psi$. This is not validity in all arithmetic structures.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.nat_models_Q`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L257-L346), the formal statement and proof.
- P. Raatikainen, “[Gödel’s Incompleteness Theorems](https://plato.stanford.edu/entries/goedel-incompleteness/),” §1.2.1, “Arithmetical Theories,” A1–A7 for the axioms; the formal proof checks their interpretations in the standard structure separately.
