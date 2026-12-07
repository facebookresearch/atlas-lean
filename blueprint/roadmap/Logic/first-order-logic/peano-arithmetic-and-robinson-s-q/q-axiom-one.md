# Zero is not a successor (axiom Q1)

The first axiom of Robinson's arithmetic Q is the sentence $\forall x \, \neg (S x = 0)$.

## Remarks

The label Q1 is the numbering in [this presentation of Q](qtheory.md). This definition names a sentence of the arithmetic language, not an assertion about every structure for that language.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.qAxiomOne`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L139-L140), the formal definition.
- P. Raatikainen, “[Gödel’s Incompleteness Theorems](https://plato.stanford.edu/entries/goedel-incompleteness/),” §1.2.1, “Arithmetical Theories,” axiom A1. The source writes $0 = Sx$ in the opposite order inside the negation; equality is symmetric.
