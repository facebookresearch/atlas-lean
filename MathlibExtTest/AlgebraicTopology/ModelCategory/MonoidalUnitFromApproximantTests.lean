/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.MonoidalUnitFromApproximant

/-! # Semantic tests for the closed-free approximant unit witness -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C] [MonoidalCategory C]
  (d : MapFactorizationData (cofibrations C) (trivialFibrations C) (initial.to (𝟙_ C)))

section Records

/-- Source conditions of the supplied record: original factor equation, cofibration, trivial
fibration, and cofibrant middle object. -/
example : d.i ≫ d.p = initial.to (𝟙_ C) ∧ cofibrations C d.i ∧ trivialFibrations C d.p ∧
    IsCofibrant d.Z :=
  ⟨d.fac, d.hi, d.hp, UnitApproximant.isCofibrant_Z d⟩

/-- The canonical lift is the lift structure's map, and it lies over the unit. -/
example {P : C} (p : P ⟶ 𝟙_ C) [IsCofibrant P] :
    UnitApproximant.approximantLift d p = (UnitApproximant.approximantLiftStruct d p).l ∧
      UnitApproximant.approximantLift d p ≫ d.p = p ∧
      initial.to P ≫ UnitApproximant.approximantLift d p = initial.to d.Z :=
  ⟨rfl, UnitApproximant.approximantLift_fac d p,
    (UnitApproximant.approximantLiftStruct d p).fac_left⟩

end Records

section Witness

variable (hTC : WhiskerRightTrivialCofibrationWeak C) {P : C} [IsCofibrant P] (p : P ⟶ 𝟙_ C)
  (hp : weakEquivalences C p) (hpX : ∀ X : C, IsCofibrant X → weakEquivalences C (p ▷ X))
  (ℓ : P ⟶ d.Z) (hℓ : ℓ ≫ d.p = p)

/-- Literal fields of the witness. -/
example : (UnitApproximant.witness d hTC p hp hpX ℓ hℓ).Q = d.Z ∧
    (UnitApproximant.witness d hTC p hp hpX ℓ hℓ).q = d.p :=
  ⟨rfl, rfl⟩

/-- The `q ▷ X` equation through the supplied lift, and its weakness. -/
example (X : C) (hX : IsCofibrant X) :
    (ℓ ▷ X) ≫ ((UnitApproximant.witness d hTC p hp hpX ℓ hℓ).q ▷ X) = p ▷ X ∧
      weakEquivalences C (ℓ ▷ X) ∧
      weakEquivalences C ((UnitApproximant.witness d hTC p hp hpX ℓ hℓ).q ▷ X) :=
  ⟨UnitApproximant.lift_whiskerRight_fac d hℓ X,
    UnitApproximant.whiskerRight_lift_weak d hTC hp hℓ X hX,
    (UnitApproximant.witness d hTC p hp hpX ℓ hℓ).tensor_weak X hX⟩

/-- The supplied lift is weak, and so is the canonical one. -/
example : weakEquivalences C ℓ ∧ weakEquivalences C (UnitApproximant.approximantLift d p) :=
  ⟨UnitApproximant.lift_weak d hp hℓ,
    UnitApproximant.lift_weak d hp (UnitApproximant.approximantLift_fac d p)⟩

/-- The witness built from the canonical lift. -/
example : MonoidalUnitAxiomWitness C :=
  UnitApproximant.witness d hTC p hp hpX (UnitApproximant.approximantLift d p)
    (UnitApproximant.approximantLift_fac d p)

/-- Through a supplied Brown copair factorization of the lift. -/
example (X : C) (hX : IsCofibrant X)
    (b : MapFactorizationData (cofibrations C) (trivialFibrations C)
      (have : IsCofibrant d.Z := UnitApproximant.isCofibrant_Z d; coprod.desc ℓ (𝟙 d.Z))) :
    weakEquivalences C (ℓ ▷ X) :=
  UnitApproximant.whiskerRight_lift_weak_of_copair d hTC hp hℓ X hX b

end Witness

section CofibrantUnit

/-- A genuine instance: if the tensor unit is cofibrant, its identity is an approximant, and the
witness keeps the supplied factor `Q = d.Z`, `q = d.p` (not `𝟙_ C`). -/
example (hTC : WhiskerRightTrivialCofibrationWeak C) [IsCofibrant (𝟙_ C)] :
    (UnitApproximant.witness d hTC (𝟙 (𝟙_ C)) (MorphismProperty.id_mem _ _)
        (fun X _ => by rw [id_whiskerRight]; exact MorphismProperty.id_mem _ _)
        (UnitApproximant.approximantLift d (𝟙 (𝟙_ C)))
        (UnitApproximant.approximantLift_fac d _)).Q = d.Z :=
  rfl

end CofibrantUnit

#print axioms HomotopicalAlgebra.UnitApproximant.witness
#print axioms HomotopicalAlgebra.UnitApproximant.whiskerRight_q_weak
#print axioms HomotopicalAlgebra.UnitApproximant.whiskerRight_lift_weak_of_copair
#print axioms HomotopicalAlgebra.UnitApproximant.approximantLift_fac
