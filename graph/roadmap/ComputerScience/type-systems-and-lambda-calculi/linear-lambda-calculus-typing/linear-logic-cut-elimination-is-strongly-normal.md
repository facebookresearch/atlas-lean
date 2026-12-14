# Girard: cut elimination for linear logic proof nets is strongly normalizing

Cut elimination in linear logic terminates whatever order the cuts are eliminated in, and the exponentials are handled by a reducibility argument rather than by a size measure.

**Theorem (Girard, 1987).** For proof nets of multiplicative exponential linear logic, and for the proof nets of second-order linear logic, the cut elimination relation is confluent and strongly normalizing: every sequence of cut reduction steps from a proof net terminates, and all maximal sequences end at the same cut-free net. In particular every provable sequent has a cut-free proof net, and the normal form is unique up to the identification of structurally equal nets. The multiplicative reductions decrease a simple size measure, while the exponential (box duplication and erasure) reductions require an argument by reducibility candidates, which also handles the second-order quantifier.

## Expansion

A formalization needs proof nets with exponential boxes, the cut reduction rules (axiom, multiplicative, exponential structural rules and box opening), and confluence by a local-confluence plus termination argument. Termination is the substantial part: a measure argument suffices for the multiplicative fragment, while boxes require interpreting each formula by a set of nets closed under reduction and under the box constructions, and proving that every net belongs to the interpretation of its conclusion.

For second-order nets the candidate interpretation must be parameterized by candidates for the quantified variables, exactly as in the proof of strong normalization for polymorphic lambda calculus.

Key unstated prerequisites needed before this node is ready for formalization:

- Proof nets with exponential boxes and the full set of cut reduction rules.
- A termination measure for the multiplicative and structural fragment.
- Reducibility candidates for exponentials and second-order quantification, with the adequacy lemma.

## Depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)

## Proof depends on

- [Cut elimination for original classical linear logic proofs](../../../Logic/proof-theory/cut-elimination-for-classical-linear-logic/canonical-pinned-api-for-the-upstream-cll-cut-el/cut-elim.md)
- [Girard's translation](../../../Logic/proof-theory/girard-s-translation-into-linear-logic/translate.md)
- [Strong normalization of System F](../normalization-and-logical-relations/strong-normalization-of-system-f.md)

## Sources

- J.-Y. Girard, Linear logic, Theoretical Computer Science 50(1) (1987), 1–101, [https://doi.org/10.1016/0304-3975(87)90045-4](https://doi.org/10.1016/0304-3975(87)90045-4) (cut elimination theorem).
