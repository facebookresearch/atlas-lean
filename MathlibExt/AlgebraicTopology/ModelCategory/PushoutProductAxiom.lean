/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantTensorPowers
public import MathlibExt.CategoryTheory.Monoidal.PushoutProductInitial

/-!
# The pushout-product part of the monoidal model axioms

The three laws concern pushout-products of two cofibrations, or of one trivial cofibration and
another cofibration, in the selected monoidal model-category setting. They are independent of a
unit witness. The generic fixed-right map-property result also requires isomorphism stability
and preservation of the two stated empty colimits.

Tensor cofibrancy and fixed-left preservation use the braided closed setting to supply the
required initial-preservation hypotheses; fixed-right preservation uses closedness and the
horizontal initial-map comparison, with braiding omitted.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.MorphismProperty
open scoped MonoidalCategory

namespace HomotopicalAlgebra

section RightTensorProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [CategoryWithCofibrations C] [HasInitial C] [HasPushouts C]

/-- In a monoidal category with cofibrations, an initial object and pushouts, right tensor by
cofibrant `K` preserves an isomorphism-stable property `P` under `PushoutProductLe P
(cofibrations C) P`. For `i : A ⟶ B` in `P`, both `tensorLeft A` and `tensorLeft B` must
preserve the empty colimit. -/
theorem whiskerRight_mem_of_isCofibrant
    (P : MorphismProperty C) [P.RespectsIso]
    (hPP : PushoutProductLe P (cofibrations C) P)
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft A)]
    [PreservesColimit (Functor.empty.{0} C) (tensorLeft B)]
    (hi : P i) : P (i ▷ K) := by
  have hbox := hPP i (initial.to K) hi ((cofibration_iff _).mp inferInstance)
  exact (P.arrow_mk_iso_iff
    (MonoidalCategory.Arrow.PushoutProduct.isInitialRightIsoOfTensor
      (Arrow.mk i) initialIsInitial (K := K)
      (IsInitial.isInitialObj (tensorLeft A) (⊥_ C) initialIsInitial)
      (IsInitial.isInitialObj (tensorLeft B) (⊥_ C) initialIsInitial))).mp hbox

end RightTensorProperty

variable (C : Type u) [Category.{v} C] [ModelCategory C] [MonoidalCategory C]

/-- The pushout-product laws for a selected model structure, with no unit
axiom or tensor-unit cofibrancy included. -/
structure MonoidalPushoutProductAxiom : Prop where
  /-- The pushout-product of two cofibrations is a cofibration. -/
  cofibration_pushoutProduct :
    PushoutProductLe (cofibrations C) (cofibrations C) (cofibrations C)
  /-- The pushout-product of a trivial cofibration on the left and a cofibration on the right is a
trivial cofibration. -/
  trivial_pushoutProduct_left :
    PushoutProductLe (trivialCofibrations C) (cofibrations C)
      (trivialCofibrations C)
  /-- The pushout-product of a cofibration on the left and a trivial cofibration on the right is a
trivial cofibration. -/
  trivial_pushoutProduct_right :
    PushoutProductLe (cofibrations C) (trivialCofibrations C)
      (trivialCofibrations C)

variable {C}

/-- The full monoidal model axioms supply their pushout-product part. This
extraction does not select or compare a unit replacement. -/
theorem IsClosedSymmetricMonoidalModelCategory.pushoutProductAxiom
    [SymmetricCategory C] [MonoidalClosed C]
    [IsClosedSymmetricMonoidalModelCategory C] :
    MonoidalPushoutProductAxiom C where
  cofibration_pushoutProduct :=
    IsClosedSymmetricMonoidalModelCategory.cofibration_pushoutProduct
  trivial_pushoutProduct_left :=
    IsClosedSymmetricMonoidalModelCategory.trivial_pushoutProduct_left
  trivial_pushoutProduct_right :=
    IsClosedSymmetricMonoidalModelCategory.trivial_pushoutProduct_right

/-- For a selected monoidal model structure in a braided category, the ordinary cofibration
pushout-product law together with the left-trivial law gives all three pushout-product laws.
The whole-arrow braiding derives the cofibration-by-trivial-cofibration right branch. -/
theorem monoidalPushoutProductAxiom_of_left [BraidedCategory C]
    (hC : PushoutProductLe (cofibrations C) (cofibrations C) (cofibrations C))
    (hT : PushoutProductLe (trivialCofibrations C) (cofibrations C)
      (trivialCofibrations C)) :
    MonoidalPushoutProductAxiom C where
  cofibration_pushoutProduct := hC
  trivial_pushoutProduct_left := hT
  trivial_pushoutProduct_right := by
    intro A B K L i j hi hj
    exact ((trivialCofibrations C).arrow_mk_iso_iff
      (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk j) (Arrow.mk i))).mp
      (hT j i hj hi)

namespace MonoidalPushoutProductAxiom

variable [BraidedCategory C] [MonoidalClosed C]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- In a braided closed monoidal model-category setting with the given pushout-product laws, two
cofibrant objects have cofibrant tensor product. The tensor adjunctions supply the required
empty-colimit preservation; no unit axiom is needed. -/
theorem isCofibrant_tensorObj (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    IsCofibrant (X ⊗ Y) :=
  isCofibrant_tensorObj_of_pushoutProduct hPP.cofibration_pushoutProduct X Y

/-- Under the pushout-product laws in a braided closed monoidal model-category setting, left
tensor by cofibrant `K` preserves cofibrations. The tensor adjunctions supply empty-colimit
preservation at both arrow endpoints. -/
theorem whiskerLeft_mem_cofibrations
    (K : C) [IsCofibrant K] {A B : C} (i : A ⟶ B)
    (hi : cofibrations C i) : cofibrations C (K ◁ i) :=
  whiskerLeft_mem_of_isCofibrant (cofibrations C)
    hPP.cofibration_pushoutProduct K i hi

/-- Under the pushout-product laws in a braided closed monoidal model-category setting, left
tensor by cofibrant `K` preserves trivial cofibrations, using the cofibration-by-trivial-
cofibration law and initial preservation. -/
theorem whiskerLeft_mem_trivialCofibrations
    (K : C) [IsCofibrant K] {A B : C} (i : A ⟶ B)
    (hi : trivialCofibrations C i) : trivialCofibrations C (K ◁ i) :=
  whiskerLeft_mem_of_isCofibrant (trivialCofibrations C)
    hPP.trivial_pushoutProduct_right K i hi

omit [BraidedCategory C] in
/-- Under the pushout-product laws in a closed monoidal model-category setting, right tensor by
cofibrant `K` preserves cofibrations. Closedness supplies empty-colimit preservation by left
tensor at both arrow endpoints; the horizontal initial-map comparison needs no braiding. -/
theorem whiskerRight_mem_cofibrations
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    (hi : cofibrations C i) : cofibrations C (i ▷ K) :=
  whiskerRight_mem_of_isCofibrant (cofibrations C)
    hPP.cofibration_pushoutProduct i K hi

omit [BraidedCategory C] in
/-- Under the pushout-product laws in a closed monoidal model-category setting, right tensor by
cofibrant `K` preserves trivial cofibrations. This uses the trivial-cofibration-by-
cofibration law and empty-colimit preservation by left tensor at both arrow endpoints, with
braiding omitted. -/
theorem whiskerRight_mem_trivialCofibrations
    {A B : C} (i : A ⟶ B) (K : C) [IsCofibrant K]
    (hi : trivialCofibrations C i) : trivialCofibrations C (i ▷ K) :=
  whiskerRight_mem_of_isCofibrant (trivialCofibrations C)
    hPP.trivial_pushoutProduct_left i K hi

/-- In the braided closed pushout-product setting, a cofibrant coordinate `K` and cofibrant
ordinary unit give cofibrant finite powers, including degree zero. The tensor adjunctions
provide empty-colimit preservation throughout the induction. -/
theorem isCofibrant_tensorPowObj
    (K : C) [IsCofibrant K] [IsCofibrant (𝟙_ C)] (r : ℕ) :
    IsCofibrant (TensorPower.tensorPowObj K r) := by
  let _ : ∀ n : ℕ, PreservesColimit (Functor.empty.{0} C)
      (tensorLeft (TensorPower.tensorPowObj K n)) := fun _ ↦ inferInstance
  exact isCofibrant_tensorPowObj_of_pushoutProduct hPP.cofibration_pushoutProduct K r

end MonoidalPushoutProductAxiom

end HomotopicalAlgebra
