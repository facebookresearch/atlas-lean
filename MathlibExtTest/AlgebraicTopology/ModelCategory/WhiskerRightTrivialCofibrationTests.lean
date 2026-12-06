/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.WhiskerRightTrivialCofibration

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open scoped MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [ModelCategory C]

/-- The corner at the chosen initial map is the right whisker after identifying its source.
The target identification is the identity on `B ⊗ X`. -/
example {A B : C} (j : A ⟶ B) (X : C) (hA : IsInitial (A ⊗ ⊥_ C))
    (hB : IsInitial (B ⊗ ⊥_ C)) :
    let e := MonoidalCategory.Arrow.PushoutProduct.isInitialRightIsoOfTensor
      (Arrow.mk j) initialIsInitial (K := X) hA hB
    e.hom.right = 𝟙 (B ⊗ X) ∧
      e.hom.left ≫ (j ▷ X) = (Arrow.mk j □ Arrow.mk (initial.to X)).hom := by
  intro e
  have hRight : e.hom.right = 𝟙 (B ⊗ X) :=
    MonoidalCategory.Arrow.PushoutProduct.isInitialRightIsoOfTensor_hom_right
      (Arrow.mk j) initialIsInitial (K := X) hA hB
  refine ⟨hRight, ?_⟩
  have hComm : e.hom.left ≫ (j ▷ X) =
      (Arrow.mk j □ Arrow.mk (initial.to X)).hom ≫ e.hom.right :=
    Arrow.w_mk_right e.hom
  have hCancel : (Arrow.mk j □ Arrow.mk (initial.to X)).hom ≫ e.hom.right =
      (Arrow.mk j □ Arrow.mk (initial.to X)).hom := by
    rw [hRight]
    exact Category.comp_id ((Arrow.mk j □ Arrow.mk (initial.to X)).hom)
  exact Eq.trans hComm hCancel

/-- The law uses the literal corner at `initial.to X`; the approximant premise reads the
weak equivalence on the corresponding right whisker. -/
example (hLaw : PushoutProductLe (trivialCofibrations C) (cofibrations C) (trivialCofibrations C))
    (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C)) {A B : C} (j : A ⟶ B)
    (hA : IsCofibrant A) (hj : trivialCofibrations C j) (X : C) (hX : IsCofibrant X) :
    trivialCofibrations C ((Arrow.mk j □ Arrow.mk (initial.to X)).hom) ∧
      weakEquivalences C (j ▷ X) :=
  ⟨hLaw j (initial.to X) hj ((cofibration_iff _).mp hX),
    whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw hInit X hX j hA hj⟩

/-- The approximant witness keeps the supplied factorization and the whiskered lift equation. -/
example (hLaw : PushoutProductLe (trivialCofibrations C) (cofibrations C) (trivialCofibrations C))
    (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C))
    (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (initial.to (𝟙_ C)))
    {P : C} [IsCofibrant P] (p : P ⟶ 𝟙_ C) (hp : weakEquivalences C p)
    (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X)) (ℓ : P ⟶ d.Z)
    (hℓ : ℓ ≫ d.p = p) (X : C) (hX : IsCofibrant X) :
    (UnitApproximant.witness d (whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw hInit)
        p hp hpX ℓ hℓ).Q = d.Z ∧
      (UnitApproximant.witness d (whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw hInit)
        p hp hpX ℓ hℓ).q = d.p ∧
      (ℓ ▷ X) ≫ (d.p ▷ X) = p ▷ X ∧
      weakEquivalences C ((UnitApproximant.witness d
        (whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw hInit) p hp hpX ℓ hℓ).q ▷ X) :=
  ⟨rfl, rfl, UnitApproximant.lift_whiskerRight_fac d hℓ X,
    (UnitApproximant.witness d (whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw hInit)
      p hp hpX ℓ hℓ).tensor_weak X hX⟩

/-- Preservation of the empty colimit by left tensoring supplies the initial tensor objects. -/
example (hLaw : PushoutProductLe (trivialCofibrations C) (cofibrations C) (trivialCofibrations C))
    [∀ Y : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft Y)] :
    WhiskerRightTrivialCofibrationWeak C :=
  whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw
    (fun Y => IsInitial.isInitialObj (tensorLeft Y) (⊥_ C) initialIsInitial)

#print axioms HomotopicalAlgebra.whiskerRightTrivialCofibrationWeak_of_pushoutProduct
