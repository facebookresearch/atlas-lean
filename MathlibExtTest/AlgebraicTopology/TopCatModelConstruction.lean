/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.TopologicalSpace.ModelCategory.LegacyTopCat.TopCatModelCompatibility

/-!
# Clients of the `TopCat` generator factorizations and model compatibility

The clients keep the original universe `u`, the original generator cardinal
`realizedGeneratorCardinal`, and the literal realized boundary and horn maps.
-/

open CategoryTheory MorphismProperty

universe u

noncomputable section

/-- The original small-object package for the realized horns. -/
example : HasSmallObjectArgument.{u} TopCat.realizedHornInclusions.{u} := inferInstance

/-- The original small-object package for the realized boundaries. -/
example : HasSmallObjectArgument.{u} TopCat.realizedBoundaryInclusions.{u} := inferInstance

example : IsWeakFactorizationSystem TopCat.realizedHornInclusions.{u}.rlp.llp
    TopCat.realizedHornInclusions.{u}.rlp := inferInstance

example : IsWeakFactorizationSystem TopCat.realizedBoundaryInclusions.{u}.rlp.llp
    TopCat.realizedBoundaryInclusions.{u}.rlp := inferInstance

/-- A literal realized horn inclusion is a weak homotopy equivalence. -/
example (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    TopCat.weakHomotopyEquivalences (SSet.toTop.{u}.map (SSet.horn n i).ι) :=
  TopCat.horn_llp_le_weakHomotopyEquivalences _
    (le_llp_rlp _ _ (TopCat.horn_mem_realizedHornInclusions n i))

/-- A literal realized horn inclusion is a boundary-LLP map. -/
example (n : ℕ) [NeZero n] (i : Fin (n + 1)) :
    TopCat.realizedBoundaryInclusions.{u}.rlp.llp (SSet.toTop.{u}.map (SSet.horn n i).ι) :=
  TopCat.realizedHornLLP_le_realizedBoundaryLLP _
    (le_llp_rlp _ _ (TopCat.horn_mem_realizedHornInclusions n i))

example {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : TopCat.realizedBoundaryInclusions.rlp f) :
    TopCat.weakHomotopyEquivalences f :=
  TopCat.realizedBoundaryRLP_le_weakHomotopyEquivalences _ hf

example {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : TopCat.realizedHornInclusions.rlp f)
    (hw : TopCat.weakHomotopyEquivalences f) : TopCat.realizedBoundaryInclusions.rlp f :=
  TopCat.hornRLP_inf_weakHomotopyEquivalences_eq_boundaryRLP.le _ ⟨hf, hw⟩

example {X Y : TopCat.{u}} {f : X ⟶ Y} (hf : TopCat.realizedBoundaryInclusions.rlp.llp f)
    (hw : TopCat.weakHomotopyEquivalences f) : TopCat.realizedHornInclusions.rlp.llp f :=
  TopCat.boundaryLLP_inf_weakHomotopyEquivalences_eq_hornLLP.le _ ⟨hf, hw⟩

/-- An arbitrary map has both factorizations, with the stated weak homotopy factors. -/
example {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (∃ (Z : TopCat.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      TopCat.realizedHornInclusions.rlp.llp i ∧ TopCat.weakHomotopyEquivalences i ∧
        TopCat.realizedHornInclusions.rlp p) ∧
    (∃ (Z : TopCat.{u}) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧
      TopCat.realizedBoundaryInclusions.rlp.llp i ∧ TopCat.realizedHornInclusions.rlp p ∧
        TopCat.weakHomotopyEquivalences p) :=
  ⟨TopCat.exists_hornLLP_weakHomotopyEquivalence_hornRLP_factorization f,
    TopCat.exists_boundaryLLP_hornRLP_weakHomotopyEquivalence_factorization f⟩

/-- Lifting a horn-LLP map against a horn-RLP map, using only the derived classes. -/
example {A B X Y : TopCat.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : TopCat.realizedBoundaryInclusions.rlp.llp i) (hiw : TopCat.weakHomotopyEquivalences i)
    (hp : TopCat.realizedHornInclusions.rlp p) : HasLiftingProperty i p :=
  TopCat.boundaryLLP_inf_weakHomotopyEquivalences_eq_hornLLP.le _ ⟨hi, hiw⟩ _ hp

end
