# Functorial small object factorization with its filtered continuity

Let A be an ordinary U-locally-presentable category and I a U-small set of maps. If the source and target of every I-map are kappa-presentable for a regular kappa in U, the kappa-stage small object construction gives a functor T:A^[1]→A^[2] factoring every f as an I-cell/retract cofibration followed by an I-injective map. T preserves kappa-filtered colimits. Such a kappa exists for the given small I.

## Proof sketch

At each stage attach a coproduct of I-cells for every commutative I-square into the current arrow. At limits take the colimit, and stop at the regular cardinal kappa; source presentability makes each square factor through an earlier stage and supplies a lift. Hom from both endpoints preserves the filtered colimits used in the square index; finite limits of sets, coproducts and the transfinite colimits preserve that continuity. The retract argument identifies the first factor with the generated weakly saturated class.

## Depends on

- [Locally presentable ordinary category](../../../../CategoryTheory/accessible-and-presentable-categories/ordinary-presentability/ordinary-locally-presentable-category.md)
- [Weakly saturated class of ordinary morphisms](weakly-saturated-morphism-class.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press(2009), corrected author edition 2August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), PropositionA.1.2.5, complete construction and filtered-continuity assertion.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SmallObject/IsCardinalForSmallObjectArgument.lean), CategoryTheory.SmallObject.functorialFactorizationData and hasFunctorialFactorization, lines 478–493.
- The mathlib Community, mathlib4 at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SmallObject/Basic.lean), CategoryTheory.MorphismProperty.llp_rlp_of_hasSmallObjectArgument, lines 108–129.
