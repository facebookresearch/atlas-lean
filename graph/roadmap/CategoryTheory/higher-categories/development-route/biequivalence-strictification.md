# Biequivalence and bicategory strictification

Develop biequivalences with actual local equivalences, quasi-inverses and coherent comparison maps. Construct the strict two-category of composable strings in a bicategory B. Its objects are those of B. Its one-cells are finite composable strings, including the empty string at each object; its two-cells are exactly the two-cells of B between the evaluations of strings. Composition of strings is concatenation, and horizontal two-cell composition uses the coherence isomorphisms between evaluated concatenations.

Construct the evaluation e : st(B) → B and singleton f : B → st(B) pseudofunctors and their biequivalence comparisons. Extend strictification to pseudofunctors and icons. Equip the evaluation biequivalence with a biadjoint biequivalence, choosing the unit, counit, their adjoint-equivalence caps and both coherent pasting identities by the biadjoint-biequivalence construction. Strictification of a bicategory does not imply strictification of every tricategory to a strict three-category.

## Depends on

- [Pseudofunctor](pseudofunctors-transformations.md)
- [Strict bicategory](bicategorical-prerequisites/strict-bicategories.md)
- [Adjunction in a bicategory](bicategorical-prerequisites/adjunctions.md)
- [Adjoint equivalence in a bicategory](bicategorical-prerequisites/adjoint-equivalences.md)
- [Strong transformation between pseudofunctors](bicategorical-prerequisites/transformations/strong-between-pseudo.md)
- [Modifications of strong transformations between pseudofunctors](bicategorical-prerequisites/transformations/modifications-pseudo-strong.md)
- [String bicategory](../free-bicategories-strictification-and-coherence/the-strict-bicategory-of-strings/string-bicategory.md) — finite strings with empty strings as identities, concatenation as composition and all two-cells between evaluations.

## Proof depends on

- [Strictness of the string bicategory](../free-bicategories-strictification-and-coherence/the-strict-bicategory-of-strings/string-strict.md) — the unit and associativity equalities for concatenation and the unitors and associator they induce.
- [Evaluation pseudofunctor](../free-bicategories-strictification-and-coherence/evaluation-of-the-strict-string-bicategory/evaluation-pseudofunctor.md) — evaluation with an initial identity, sending the empty string at $a$ to $1_a$ and a singleton $(g)$ with source $a$ to $g \circ 1_a$.

## Expansion

1. Biequivalence recognition and coherent inverse data.
2. The singleton pseudofunctor and an evaluation pseudofunctor that sends each singleton $(g)$ to $g$ itself.
3. Local equivalences, ef = id and the comparison fe ≅ id.
4. Strictification on pseudofunctors and icons, retaining every original two-cell between evaluated strings; the unit, counit and two triangle equations of its two-adjunction.
5. Both complete biadjoint-biequivalence pasting identities for the chosen evaluation and singleton quasi-inverse, with the unit/counit transformations and their adjunction caps. The upgrade chooses coherent comparison data; it does not assert that arbitrary preassigned unit and counit data already satisfy these pastings. Object and cell universes may be chosen independently, with finite strings and hom collections formed in the corresponding universes.

## References

- Nick Gurski, [*The monoidal structure of strictification*](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/28/1/28-01.pdf), Theory and Applications of Categories 28(1), 2013, pp. 1–23: Section 4 (pp. 14–17) for the strings, evaluation, singleton and icon construction, and Theorem 4.1 for the two-adjunction.
- Nick Gurski, [*Biequivalences in tricategories*](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/26/14/26-14.pdf), Theory and Applications of Categories 26(14), 2012, pp. 349–384: Definitions 2.1 and 2.3, including Figures 1 and 2, and Theorem 3.2 for the biadjoint-biequivalence upgrade in the tricategory of bicategories. Theorem 4.5 gives the general tricategorical result.
