/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.WhiskerRightTrivialCofibration

/-! # Semantic tests: closed-free tensoring of trivial cofibrations and the unit witness -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

section Corner

variable {A B : C} (j : A ⟶ B) (X : C) (hA : IsInitial (A ⊗ ⊥_ C)) (hB : IsInitial (B ⊗ ⊥_ C))

/-- The actual square: top `j ▷ ⊥`, left `A ◁ (⊥ ⟶ X)`, right leg the identity of `A ⊗ X`; its
corner is literally `j ▷ X`, and the left injection composes to `B ◁ (⊥ ⟶ X)`. -/
example : (initialCornerSquare j X hA hB).desc (B ◁ initial.to X) (j ▷ X)
      (whisker_exchange j (initial.to X)).symm = j ▷ X ∧
    hB.to (A ⊗ X) ≫ (initialCornerSquare j X hA hB).desc (B ◁ initial.to X) (j ▷ X)
      (whisker_exchange j (initial.to X)).symm = B ◁ initial.to X :=
  ⟨initialCorner_eq j X _, (initialCornerSquare j X hA hB).inl_desc _ _ _⟩

/-- A supplied trivial pushout-product condition on `(j, ⊥ ⟶ X)` gives `j ▷ X` a trivial
cofibration. -/
example (hPP : ∀ {P : C} {l : B ⊗ ⊥_ C ⟶ P} {r : A ⊗ X ⟶ P}
      (hP : IsPushout (j ▷ ⊥_ C) (A ◁ initial.to X) l r),
      trivialCofibrations C (hP.desc (B ◁ initial.to X) (j ▷ X)
        (whisker_exchange j (initial.to X)).symm)) :
    trivialCofibrations C (j ▷ X) :=
  whiskerRight_mem_trivialCofibrations_of_pushoutProduct j X hA hB hPP

end Corner

section Law

variable (hLaw : TrivialPushoutProductLaw (C := C)) (hInit : ∀ Y : C, IsInitial (Y ⊗ ⊥_ C))

/-- The law and the initial tensor objects give `j ▷ X` a trivial cofibration. -/
example {A B : C} (j : A ⟶ B) (hj : trivialCofibrations C j) (X : C) (hX : IsCofibrant X) :
    trivialCofibrations C (j ▷ X) :=
  whiskerRight_mem_trivialCofibrations_of_law hLaw hInit j hj X hX

/-- **Connection to the approximant theorem.** With the law and initial tensor objects, a supplied
initial-unit factorization `d`, approximant `p` and lift `ℓ` give the unit witness with `Q = d.Z`,
`q = d.p`, and its `q ▷ X` condition, with no braiding or closed structure. -/
example (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (initial.to (𝟙_ C)))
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

end Law

section Preservation

/-- The initial tensor objects from preservation of the empty colimit by left tensoring, fed to
the premise of the approximant theorem. -/
example (hLaw : TrivialPushoutProductLaw (C := C))
    [∀ Y : C, PreservesColimit (Functor.empty.{0} C) (tensorLeft Y)] :
    WhiskerRightTrivialCofibrationWeak C :=
  whiskerRightTrivialCofibrationWeak_of_pushoutProduct hLaw (fun Y => isInitial_tensor_initial Y)

end Preservation

#print axioms HomotopicalAlgebra.whiskerRight_mem_trivialCofibrations_of_pushoutProduct
#print axioms HomotopicalAlgebra.whiskerRightTrivialCofibrationWeak_of_pushoutProduct
#print axioms HomotopicalAlgebra.initialCornerSquare
#print axioms HomotopicalAlgebra.initialCorner_eq
