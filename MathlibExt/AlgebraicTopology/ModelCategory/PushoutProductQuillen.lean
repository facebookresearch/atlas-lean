/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.AlgebraicTopology.ModelCategory.PushoutProductAxiom
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenAdjunction

/-!
# Tensor Quillen adjunctions from pushout-products

The adjunctions are the actual closed tensor adjunction and its braided
right-tensor transport. Their Quillen proofs require the selected
pushout-product laws and a cofibrant tensor factor. No unit witness is used.
The right-tensor Hom correspondence, unit and counit retain the original
braiding and closed evaluation maps.

## References

* M. Hovey, *Model Categories*, Remark 4.2.3.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory
open scoped MonoidalCategory

namespace HomotopicalAlgebra

section ClosedAdjunction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalClosed C]

/-- In a braided closed monoidal category, transport the left tensor adjunction through the
given braiding to `tensorRight K ⊣ ihom K`. This structural adjunction is defined for any
`K`, before any model or cofibrancy condition. -/
noncomputable def tensorRightIhomAdjunction (K : C) :
    tensorRight K ⊣ ihom K :=
  (ihom.adjunction K).ofNatIsoLeft (tensorLeftIsoTensorRight K)

/-- In a braided closed monoidal category, the transpose of `X ⊗ K ⟶ Y` is ordinary closed
currying after the given map `(β_ K X).hom`; no model or cofibrancy hypothesis is used. -/
@[simp, nolint simpNF] -- simpNF only sees `tensorRight` unfolding in the hom type
theorem tensorRightIhomAdjunction_homEquiv_apply
    (K : C) {X Y : C} (f : X ⊗ K ⟶ Y) :
    (tensorRightIhomAdjunction K).homEquiv X Y f =
      MonoidalClosed.curry ((β_ K X).hom ≫ f) := by
  rw [tensorRightIhomAdjunction, Adjunction.homEquiv_ofNatIsoLeft_apply]
  exact MonoidalClosed.homEquiv_apply_eq _

/-- In a braided closed monoidal category, the inverse transpose of `X ⟶ ihom K Y` is `(β_ K
X).inv` followed by ordinary closed uncurrying. -/
@[simp, nolint simpNF] -- simpNF only sees `tensorRight` unfolding in the hom type
theorem tensorRightIhomAdjunction_homEquiv_symm_apply
    (K : C) {X Y : C} (g : X ⟶ (ihom K).obj Y) :
    ((tensorRightIhomAdjunction K).homEquiv X Y).symm g =
      (β_ K X).inv ≫ MonoidalClosed.uncurry g := by
  rw [tensorRightIhomAdjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply]
  rw [MonoidalClosed.homEquiv_symm_apply_eq]
  rfl

/-- The right tensor unit is the original closed unit followed by the
internal-Hom image of the actual braiding. -/
@[simp]
theorem tensorRightIhomAdjunction_unit_app (K X : C) :
    (tensorRightIhomAdjunction K).unit.app X =
      (ihom.coev K).app X ≫ (ihom K).map (β_ K X).hom :=
  rfl

/-- The right tensor counit is inverse braiding followed by the original
closed evaluation. -/
@[simp]
theorem tensorRightIhomAdjunction_counit_app (K Y : C) :
    (tensorRightIhomAdjunction K).counit.app Y =
      (β_ K ((ihom K).obj Y)).inv ≫ (ihom.ev K).app Y :=
  rfl

end ClosedAdjunction

namespace MonoidalPushoutProductAxiom

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
variable (hPP : MonoidalPushoutProductAxiom C)
include hPP

/-- Under the pushout-product laws in a braided closed monoidal model-category setting,
tensoring on the left by cofibrant `K` is left Quillen, with `ihom K` as right adjoint.
Initial preservation follows from the tensor adjunctions; no unit witness is needed. -/
theorem ihomAdjunction_isQuillenAdjunction
    (K : C) [IsCofibrant K] :
    (ihom.adjunction K).IsQuillenAdjunction where
  preservesCofibrations := fun _ _ i hi ↦ hPP.whiskerLeft_mem_cofibrations K i hi
  preservesTrivialCofibrations :=
    fun _ _ i hi ↦ hPP.whiskerLeft_mem_trivialCofibrations K i hi

/-- Under the pushout-product laws in a braided closed monoidal model-category setting,
tensoring on the right by cofibrant `K` is left Quillen for the braided transported
adjunction. Its proof uses the ordinary cofibration law, the left-trivial law and the
horizontal initial-map comparison. -/
theorem tensorRightIhomAdjunction_isQuillenAdjunction
    (K : C) [IsCofibrant K] :
    (tensorRightIhomAdjunction K).IsQuillenAdjunction where
  preservesCofibrations := fun _ _ i hi ↦ hPP.whiskerRight_mem_cofibrations i K hi
  preservesTrivialCofibrations :=
    fun _ _ i hi ↦ hPP.whiskerRight_mem_trivialCofibrations i K hi

/-- Under the pushout-product laws in a braided closed monoidal model-category setting, internal
Hom from cofibrant `K` preserves fibrations, as the right adjoint of the resulting left
Quillen tensor functor. -/
theorem ihom_mem_fibrations
    (K : C) [IsCofibrant K] {X Y : C} (p : X ⟶ Y)
    (hp : fibrations C p) : fibrations C ((ihom K).map p) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.preservesFibrations
    (adj := ihom.adjunction K) p hp

/-- Under the pushout-product laws in a braided closed monoidal model-category setting, internal
Hom from cofibrant `K` preserves trivial fibrations. -/
theorem ihom_mem_trivialFibrations
    (K : C) [IsCofibrant K] {X Y : C} (p : X ⟶ Y)
    (hp : trivialFibrations C p) : trivialFibrations C ((ihom K).map p) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.preservesTrivialFibrations
    (adj := ihom.adjunction K) p hp

/-- For the pushout-product-compatible closed structure in the braided monoidal model-category
setting, internal Hom from cofibrant `K` into fibrant `Y` is fibrant. -/
theorem isFibrant_ihom_obj (K Y : C) [IsCofibrant K] [IsFibrant Y] :
    IsFibrant ((ihom K).obj Y) := by
  let _ : (ihom.adjunction K).IsQuillenAdjunction :=
    hPP.ihomAdjunction_isQuillenAdjunction K
  exact Adjunction.IsQuillenAdjunction.preservesFibrantObjects
    (adj := ihom.adjunction K) inferInstance

end MonoidalPushoutProductAxiom

end HomotopicalAlgebra
