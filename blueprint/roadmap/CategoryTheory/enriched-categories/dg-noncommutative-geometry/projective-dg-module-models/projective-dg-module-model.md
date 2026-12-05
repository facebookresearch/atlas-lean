# The projective DG-module model structure

The category of right DG modules over any small DG category T and commutative ring R has the cofibrantly generated projective model structure with I_T and J_T as above. Weak equivalences are objectwise quasi-isomorphisms, fibrations are objectwise degreewise epimorphisms, and every object is fibrant. Its cofibrant objects lift maps through every objectwise surjective quasi-isomorphism, and this characterizes them.

## Proof sketch

The small object argument gives both functorial factorizations. The lifting classification identifies I-injectives with weak J-injectives. A J-cell map adds sums of contractible free disks, so it is a weak equivalence and an I-cofibration. Factor a weak I-cofibration by J-cells followed by a J-injective: two-out-of-three makes the second map I-injective, so the lifting/retract argument makes the original map a J-cofibration. These identities give the two model weak factorization systems and all model axioms. The terminal map is always degreewise surjective.

## Depends on

- [Generating cells of the projective DG-module model](projective-dg-module-cells.md)
- [Is Cofibrant Module](../../../not-yet-classified/dgquasi-functor-models/is-cofibrant-module.md)
- [Is Module Trivial Fibration](../../../not-yet-classified/dgquasi-functor-models/is-module-trivial-fibration.md)

## Proof depends on

- [Lifting against DG cells detects projective fibrations](dg-cell-lifting-classification.md)
- [DG projective cells are finitely presentable](dg-cells-smallness.md)
- [Limits and colimits of DG modules](dg-module-colimits.md)
- [Free DG disk cells are trivial cofibrations](dg-trivial-cell-compositions.md)
- [Functorial factorization by the small object argument](../../../morphism-and-object-properties/small-object-factorizations/small-object-functorial-factorization.md)

## Sources

- Bernhard Keller, On differential graded categories, Proceedings of ICM Madrid 2006, Volume II, 151–190; locators in the [author copy dated 26 February 2006](https://webusers.imj-prg.fr/~bernhard.keller/publ/dgcat.pdf), Theorem 3.2(1), p. 6, complete projective model and all-object fibrancy statement.
- Bertrand Toën, The homotopy theory of dg-categories and derived Morita theory, Inventiones mathematicae 167 (2007), 615–667, DOI 10.1007/s00222-006-0025-y; locators in the [arXiv:math/0408337v7 edition, 19 October 2006](https://arxiv.org/pdf/math/0408337v7), Definition 3.1 and ensuing cofibrantly generated C(R)-model construction, p. 12.
