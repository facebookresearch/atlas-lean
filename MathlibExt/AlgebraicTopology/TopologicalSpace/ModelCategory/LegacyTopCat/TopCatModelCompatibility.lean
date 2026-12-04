/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatHornCellWeakHomotopy
public import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatModelCompatibilityFromSSet
public import MathlibExt.AlgebraicTopology.SimplicialSet.ModelCategory.KanComplexBoundaryRLPRecognition

/-!
# Factorizations and model compatibility for the realized generators in `TopCat`

Let `I` and `J` be the realized boundary and horn inclusions
`TopCat.realizedBoundaryInclusions` and `TopCat.realizedHornInclusions`, and let
`W` be `TopCat.weakHomotopyEquivalences`, the inverse image of `SSet.KanComplex.W`
under the singular functor. Both small-object weak factorization systems use
the original cardinal `realizedGeneratorCardinal` in the same universe `u`.

This file discharges the three inputs of the conditional compatibility layer
from proved results, without assuming any of the conclusions:

* `TopCat.horn_llp_le_weakHomotopyEquivalences`: `J.rlp.llp ≤ W`, by the
  closed-T1 transfinite closure at the original cardinal ordinal;
* `SSet.KanComplex.I_rlp_to_W_kanRestricted`: a boundary-RLP map between Kan
  complexes is a simplicial weak equivalence;
* `SSet.modelCategoryQuillen.J_rlp_inf_W_le_I_rlp`: a Kan fibration that is a
  weak equivalence has the boundary right lifting property.

Consequently `I.rlp ≤ W`, `J.rlp ⊓ W = I.rlp`, and `I.rlp.llp ⊓ W = J.rlp.llp`.
Every map factors as a `J`-cofibration that is a weak homotopy equivalence
followed by a `J`-fibration, and as an `I`-cofibration followed by an
`I`-fibration that is a weak homotopy equivalence.

No model-category instance, cofibrant-generation recognition theorem, or
`CategoryWithWeakEquivalences` instance is introduced here.

## References

* M. Hovey, *Model Categories*, Theorem 2.1.19 and Section 2.4.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Chapter I.
-/

@[expose] public section

open CategoryTheory MorphismProperty

universe u

namespace TopCat

/-- Every boundary-RLP map of topological spaces is a weak homotopy equivalence. -/
theorem realizedBoundaryRLP_le_weakHomotopyEquivalences :
    realizedBoundaryInclusions.{u}.rlp ≤ weakHomotopyEquivalences :=
  boundaryRLP_le_weakHomotopyEquivalences_of_kanRestricted_Irlp_le_W
    SSet.KanComplex.I_rlp_to_W_kanRestricted

/-- The horn-RLP weak homotopy equivalences are exactly the boundary-RLP maps. -/
theorem hornRLP_inf_weakHomotopyEquivalences_eq_boundaryRLP :
    realizedHornInclusions.{u}.rlp ⊓ weakHomotopyEquivalences =
      realizedBoundaryInclusions.{u}.rlp :=
  hornRLP_inf_W_eq_boundaryRLP_of_sSet horn_llp_le_weakHomotopyEquivalences
    SSet.KanComplex.I_rlp_to_W_kanRestricted SSet.modelCategoryQuillen.J_rlp_inf_W_le_I_rlp

/-- The boundary-LLP weak homotopy equivalences are exactly the horn-LLP maps. -/
theorem boundaryLLP_inf_weakHomotopyEquivalences_eq_hornLLP :
    realizedBoundaryInclusions.{u}.rlp.llp ⊓ weakHomotopyEquivalences =
      realizedHornInclusions.{u}.rlp.llp :=
  boundaryLLP_inf_W_eq_hornLLP_of_sSet horn_llp_le_weakHomotopyEquivalences
    SSet.modelCategoryQuillen.J_rlp_inf_W_le_I_rlp

/-- Every horn-LLP map is a boundary-LLP map. -/
theorem realizedHornLLP_le_realizedBoundaryLLP :
    realizedHornInclusions.{u}.rlp.llp ≤ realizedBoundaryInclusions.{u}.rlp.llp :=
  boundaryLLP_inf_weakHomotopyEquivalences_eq_hornLLP.ge.trans inf_le_left

/-- Every map factors as a horn-LLP weak homotopy equivalence followed by a
horn-RLP map. -/
theorem exists_hornLLP_weakHomotopyEquivalence_hornRLP_factorization
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∃ (Z : TopCat.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      realizedHornInclusions.{u}.rlp.llp i ∧ weakHomotopyEquivalences i ∧
        realizedHornInclusions.{u}.rlp p := by
  obtain ⟨Z, i, p, fac, hi, hp⟩ :=
    factorizationData realizedHornInclusions.{u}.rlp.llp realizedHornInclusions.{u}.rlp f
  exact ⟨Z, i, p, fac, hi, horn_llp_le_weakHomotopyEquivalences _ hi, hp⟩

/-- Every map factors as a boundary-LLP map followed by a horn-RLP weak homotopy
equivalence, i.e. a boundary-RLP map. -/
theorem exists_boundaryLLP_hornRLP_weakHomotopyEquivalence_factorization
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∃ (Z : TopCat.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      realizedBoundaryInclusions.{u}.rlp.llp i ∧ realizedHornInclusions.{u}.rlp p ∧
        weakHomotopyEquivalences p := by
  obtain ⟨Z, i, p, fac, hi, hp⟩ :=
    factorizationData realizedBoundaryInclusions.{u}.rlp.llp
      realizedBoundaryInclusions.{u}.rlp f
  have hp' := hornRLP_inf_weakHomotopyEquivalences_eq_boundaryRLP.ge _ hp
  exact ⟨Z, i, p, fac, hi, hp'.1, hp'.2⟩

end TopCat
