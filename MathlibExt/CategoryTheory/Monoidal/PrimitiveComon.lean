/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The primitive comonoid on a unit biproduct

Let `C` be a preadditive monoidal category with tensor additive in both
variables. Write `I` for its monoidal unit and choose the binary biproduct
`B = I ⊞ K`, with inclusions `i : I → B` and `j : K → B`.

The counit is `[id,0]`. The comultiplication is determined by
`i ≫ Δ = λ_I⁻¹ ≫ (i ⊗ i)` and
`j ≫ Δ = λ_K⁻¹ ≫ (i ⊗ j) + ρ_K⁻¹ ≫ (j ⊗ i)`.
Thus the unit summand is group-like and the `K` summand is primitive.
These maps define a comonoid, and `i` is a comonoid morphism from the
canonical unit comonoid. The projection formulas are available for rewriting.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v

namespace CategoryTheory.ComonObj

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (K : C) [HasBinaryBiproduct (𝟙_ C) K]

/-- The counit restricts to the identity on `I` and vanishes on `K`. -/
abbrev primitiveCounit : (𝟙_ C) ⊞ K ⟶ 𝟙_ C := biprod.desc (𝟙 _) 0

/-- Comultiplication is group-like on `I` and has the two primitive tensor legs on `K`. -/
abbrev primitiveComul : (𝟙_ C) ⊞ K ⟶ ((𝟙_ C) ⊞ K) ⊗ ((𝟙_ C) ⊞ K) :=
  biprod.desc
    ((λ_ (𝟙_ C)).inv ≫
      ((biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ⊗ₘ biprod.inl))
    ((λ_ K).inv ≫
        ((biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ⊗ₘ (biprod.inr : K ⟶ (𝟙_ C) ⊞ K)) +
      (ρ_ K).inv ≫
        ((biprod.inr : K ⟶ (𝟙_ C) ⊞ K) ⊗ₘ (biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K)))

variable [MonoidalPreadditive C]

/-- The primitive comonoid structure on `I ⊞ K`. -/
def primitive : ComonObj ((𝟙_ C) ⊞ K) where
  counit := primitiveCounit K
  comul := primitiveComul K
  counit_comul := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, primitiveCounit,
        biprod.inl_desc, MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, primitiveCounit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, primitiveCounit,
        biprod.inl_desc, MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, primitiveCounit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_zero,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, biprod.inl_desc]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_add,
        MonoidalPreadditive.add_tensor, add_assoc]
      congr 1
      · monoidal
      · congr 1 <;> monoidal

omit [MonoidalPreadditive C] in
/-- The counit restricts to the identity on the unit summand. -/
@[reassoc (attr := simp)]
theorem inl_primitiveCounit :
    (biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ≫ primitiveCounit K = 𝟙 _ := by
  simp only [primitiveCounit, biprod.inl_desc]

omit [MonoidalPreadditive C] in
/-- The counit annihilates the `K` summand. -/
@[reassoc (attr := simp)]
theorem inr_primitiveCounit :
    (biprod.inr : K ⟶ (𝟙_ C) ⊞ K) ≫ primitiveCounit K = 0 := by
  simp only [primitiveCounit, biprod.inr_desc]

omit [MonoidalPreadditive C] in
/-- The unit inclusion is group-like. -/
@[reassoc (attr := simp)]
theorem inl_primitiveComul :
    (biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ≫ primitiveComul K =
      (λ_ (𝟙_ C)).inv ≫
        ((biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ⊗ₘ biprod.inl) := by
  simp only [primitiveComul, biprod.inl_desc]

omit [MonoidalPreadditive C] in
/-- The coproduct of the `K` summand is the sum of its left and right primitive legs. -/
@[reassoc (attr := simp)]
theorem inr_primitiveComul :
    (biprod.inr : K ⟶ (𝟙_ C) ⊞ K) ≫ primitiveComul K =
      (λ_ K).inv ≫
          ((biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) ⊗ₘ (biprod.inr : K ⟶ (𝟙_ C) ⊞ K)) +
        (ρ_ K).inv ≫
          ((biprod.inr : K ⟶ (𝟙_ C) ⊞ K) ⊗ₘ (biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K)) := by
  simp only [primitiveComul, biprod.inr_desc]

/-- The unit inclusion is a comonoid morphism from the canonical unit to the primitive comonoid. -/
def primitiveCoaugmentationHom :
    letI : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
    letI := primitive K
    IsComonHom (biprod.inl : (𝟙_ C) ⟶ (𝟙_ C) ⊞ K) := by
  letI : ComonObj (𝟙_ C) := ComonObj.instTensorUnit C
  letI := primitive K
  exact
    { hom_counit := by simp only [primitiveCounit, biprod.inl_desc]
      hom_comul := by simp only [primitiveComul, biprod.inl_desc] }

end CategoryTheory.ComonObj
