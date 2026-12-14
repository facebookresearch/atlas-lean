/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration

/-!
# Section of the coaugmentation coideal

The original counit complement descends to a section of the coaugmentation
cokernel. The reduced comultiplication followed by the tensor of the sections
recovers the original comultiplication projected into the counit complement
on both factors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] ComonObj.instTensorUnit

namespace CochainComplex

open HomComplex

universe u
variable {R : Type u} [CommRing R]
variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]

variable {C : CochainComplex (ModuleCat.{u} R) ℤ} [ComonObj C]

/-- Descend the original counit complement through the native coaugmentation cokernel. -/
def coaugCoidealSection
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C) (hη : IsComonHom η) :
    coaugCoideal η ⟶ C :=
  coaugCoideal_desc η (𝟙 C - ComonObj.counit ≫ η) (by
    let _ : IsComonHom η := hη
    have hunit : η ≫ ComonObj.counit =
        𝟙 (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) := IsComonHom.hom_counit η
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hunit,
      Category.id_comp, sub_self])

/-- The actual projection followed by the section is the original counit complement. -/
theorem coaugCoidealπ_comp_coaugCoidealSection
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C) (hη : IsComonHom η) :
    coaugCoidealπ η ≫ coaugCoidealSection η hη = 𝟙 C - ComonObj.counit ≫ η :=
  coaugCoideal_π_desc η _ _

omit [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
  [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
  [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z] in
private theorem resolutionTensorHom_add_left
    {A B X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f g : A ⟶ B) (h : X ⟶ Y) :
    HomologicalComplex.tensorHom (f + g) h =
      HomologicalComplex.tensorHom f h + HomologicalComplex.tensorHom g h := by
  apply Cochain.ofHom_injective
  simp only [Cochain.ofHom_add, ← Cochain.tensor_ofHom, Cochain.tensor_add_left]

omit [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
  [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
  [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z] in
private theorem resolutionTensorHom_add_right
    {A B X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) (g h : X ⟶ Y) :
    HomologicalComplex.tensorHom f (g + h) =
      HomologicalComplex.tensorHom f g + HomologicalComplex.tensorHom f h := by
  apply Cochain.ofHom_injective
  simp only [Cochain.ofHom_add, ← Cochain.tensor_ofHom, Cochain.tensor_add_right]

private theorem reducedComul_tensor_counitComplement
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (h : IsRedComul η Δbar) :
    Δbar ≫ HomologicalComplex.tensorHom (𝟙 C - ComonObj.counit ≫ η)
      (𝟙 C - ComonObj.counit ≫ η) = Δbar := by
  let ε := ComonObj.counit (X := C)
  let σ := 𝟙 C - ε ≫ η
  have hLeft : Δbar ≫ HomologicalComplex.tensorHom (ε ≫ η) (𝟙 C) = 0 := by
    have hTensor : HomologicalComplex.tensorHom (ε ≫ η) (𝟙 C) =
        HomologicalComplex.tensorHom ε (𝟙 C) ≫ HomologicalComplex.tensorHom η (𝟙 C) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp]
    rw [hTensor, ← Category.assoc, h.2.2.2.1, zero_comp]
  have hRight : Δbar ≫ HomologicalComplex.tensorHom (𝟙 C) (ε ≫ η) = 0 := by
    have hTensor : HomologicalComplex.tensorHom (𝟙 C) (ε ≫ η) =
        HomologicalComplex.tensorHom (𝟙 C) ε ≫ HomologicalComplex.tensorHom (𝟙 C) η := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp]
    rw [hTensor, ← Category.assoc, h.2.2.2.2, zero_comp]
  have hFirst : Δbar ≫ HomologicalComplex.tensorHom σ (𝟙 C) = Δbar := by
    have hSum : HomologicalComplex.tensorHom σ (𝟙 C) +
        HomologicalComplex.tensorHom (ε ≫ η) (𝟙 C) =
          HomologicalComplex.tensorHom (𝟙 C) (𝟙 C) := by
      rw [← resolutionTensorHom_add_left, sub_add_cancel]
    have hValue := congrArg (fun f => Δbar ≫ f) hSum
    rw [Preadditive.comp_add, hLeft, add_zero,
      HomologicalComplex.tensorHom_id_id, Category.comp_id] at hValue
    exact hValue
  have hSecond : Δbar ≫ HomologicalComplex.tensorHom (𝟙 C) σ = Δbar := by
    have hSum : HomologicalComplex.tensorHom (𝟙 C) σ +
        HomologicalComplex.tensorHom (𝟙 C) (ε ≫ η) =
          HomologicalComplex.tensorHom (𝟙 C) (𝟙 C) := by
      rw [← resolutionTensorHom_add_right, sub_add_cancel]
    have hValue := congrArg (fun f => Δbar ≫ f) hSum
    rw [Preadditive.comp_add, hRight, add_zero,
      HomologicalComplex.tensorHom_id_id, Category.comp_id] at hValue
    exact hValue
  change Δbar ≫ HomologicalComplex.tensorHom σ σ = Δbar
  calc
    Δbar ≫ HomologicalComplex.tensorHom σ σ =
        Δbar ≫ (HomologicalComplex.tensorHom σ (𝟙 C) ≫
          HomologicalComplex.tensorHom (𝟙 C) σ) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    _ = Δbar := by rw [← Category.assoc, hFirst, hSecond]

/-- The descended original reduced coproduct recovers the actual operation through both sections. -/
theorem redComul_comp_coaugCoidealSections
    (η : 𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C) (h : IsRedComul η Δbar) :
    redComul η Δbar h ≫ HomologicalComplex.tensorHom
        (coaugCoidealSection η h.1) (coaugCoidealSection η h.1) =
      coaugCoidealSection η h.1 ≫ Δbar := by
  let π := coaugCoidealπ η
  let s := coaugCoidealSection η h.1
  let _ : Epi π := by
    change Epi (cokernel.π η)
    infer_instance
  apply (cancel_epi π).1
  have hL : π ≫ (redComul η Δbar h ≫ HomologicalComplex.tensorHom s s) = Δbar := by
    change coaugCoidealπ η ≫ (redComul η Δbar h ≫ HomologicalComplex.tensorHom s s) = Δbar
    rw [← Category.assoc, redComul_π, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, coaugCoidealπ_comp_coaugCoidealSection]
    exact reducedComul_tensor_counitComplement η Δbar h
  have hR : π ≫ (s ≫ Δbar) = Δbar := by
    rw [← Category.assoc, coaugCoidealπ_comp_coaugCoidealSection, Preadditive.sub_comp,
      Category.id_comp, Category.assoc, h.2.2.1, comp_zero, sub_zero]
  exact hL.trans hR.symm

end CochainComplex
