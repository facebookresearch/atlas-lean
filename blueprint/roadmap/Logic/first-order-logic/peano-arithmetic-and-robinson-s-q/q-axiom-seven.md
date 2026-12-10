# Every nonzero number is a successor (axiom Q7)

The seventh axiom of Robinson's arithmetic Q is the sentence
$\forall x \, (\neg (x = 0) \to \exists y \, (x = S y))$: every number is $0$ or a successor.

## Remarks

The label Q7 is the numbering in [this presentation of Q](qtheory.md). The displayed implication is part of the object-language sentence, not a rule of inference.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.qAxiomSeven`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L166-L168), the formal definition.
- P. Raatikainen, “[Gödel’s Incompleteness Theorems](https://plato.stanford.edu/entries/goedel-incompleteness/),” §1.2.1, “Arithmetical Theories,” axiom A3.
