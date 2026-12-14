/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelProductNaturality
public import Mathlib.Algebra.Homology.Single

/-!
# Specified multiplication on the native degree-zero single complex

A map V ⊗ V → V gives a complex map between the tensor of the two native
degree-zero singles and the same single. Native tensor descent constructs its
components. The source is zero outside degree zero, so compatibility with the
complex differentials requires no additional equation on the multiplication.

The multiplication keeps the actual degree-zero tensor summand and is natural
under an ordinary multiplication-compatible module map. No unit or monoid
structure on V or on a coefficient kernel is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

namespace CochainComplex

variable {R : Type*} [CommRing R]
  [∀ (X Y : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X Y]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (W X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ (ModuleCat R)), GradedObject.HasGoodTensorTensor₂₃ X Y Z]

local notation "S₀" =>
  (fun (V : ModuleCat R) => (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).obj V)

private theorem singleTensorSummand_isZero (V : ModuleCat R) (p q : ℤ)
    (h : p ≠ 0 ∨ q ≠ 0) : IsZero ((S₀ V).X p ⊗ (S₀ V).X q) := by
  rcases h with hp | hq
  · exact (tensorRight ((S₀ V).X q)).map_isZero
      (isZero_single_obj_X (.up ℤ) 0 V p hp)
  · exact (tensorLeft ((S₀ V).X p)).map_isZero
      (isZero_single_obj_X (.up ℤ) 0 V q hq)

private theorem singleTensor_X_isZero (V : ModuleCat R) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((S₀ V ⊗ S₀ V).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro p q hpq
  have hpq' : p + q = n := hpq
  exact (singleTensorSummand_isZero V p q (by omega)).eq_of_src _ _

/-- The original degree-zero multiplication on each native tensor summand. -/
def singleRawMulFamily {V : ModuleCat R} (μ : V ⊗ V ⟶ V)
    (p q n : ℤ) (hpq : p + q = n) :
    (S₀ V).X p ⊗ (S₀ V).X q ⟶ (S₀ V).X n :=
  if hp : p = 0 then
    if hq : q = 0 then by
      subst p
      subst q
      have hn : n = 0 := by omega
      subst n
      exact ((singleObjXSelf (.up ℤ) 0 V).hom ⊗ₘ
        (singleObjXSelf (.up ℤ) 0 V).hom) ≫ μ ≫ (singleObjXSelf (.up ℤ) 0 V).inv
    else 0
  else 0

/-- Native tensor descent of the specified multiplication in each degree. -/
def singleRawMulComponent {V : ModuleCat R} (μ : V ⊗ V ⟶ V) (n : ℤ) :
    (S₀ V ⊗ S₀ V).X n ⟶ (S₀ V).X n :=
  HomologicalComplex.mapBifunctorDesc (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun p q hpq ↦ singleRawMulFamily μ p q n hpq)

/-- Lift a specified module multiplication through the original single tensor descent. -/
def singleRawMul {V : ModuleCat R} (μ : V ⊗ V ⟶ V) : S₀ V ⊗ S₀ V ⟶ S₀ V where
  f n := singleRawMulComponent μ n
  comm' i j hij := by
    rw [single_obj_d, comp_zero]
    by_cases hj : j = 0
    · have hij' : i + 1 = j := hij
      have hi : i ≠ 0 := by omega
      exact (singleTensor_X_isZero V i hi).eq_of_src _ _
    · exact (isZero_single_obj_X (.up ℤ) 0 V j hj).eq_of_tgt _ _

/-- The actual tensor summand is multiplied by the specified original module map. -/
@[reassoc]
theorem singleRawMul_ι {V : ModuleCat R} (μ : V ⊗ V ⟶ V) :
    ιTensorObj (S₀ V) (S₀ V) 0 0 0 rfl ≫ (singleRawMul μ).f 0 =
      ((singleObjXSelf (.up ℤ) 0 V).hom ⊗ₘ
        (singleObjXSelf (.up ℤ) 0 V).hom) ≫ μ ≫ (singleObjXSelf (.up ℤ) 0 V).inv := by
  simp only [singleRawMul, singleRawMulComponent, HomologicalComplex.ι_mapBifunctorDesc,
    singleRawMulFamily, dif_pos rfl]

/-- Original point maps retain the specified multiplication on the actual tensor summand. -/
@[reassoc]
theorem singleRawMul_tensorMap_ι {V₁ V₂ V : ModuleCat R} (μ : V ⊗ V ⟶ V)
    (f : V₁ ⟶ V) (g : V₂ ⟶ V) :
    ιTensorObj (S₀ V₁) (S₀ V₂) 0 0 0 rfl ≫
        ((((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f) ⊗ₘ
          ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map g)) ≫ singleRawMul μ).f 0 =
      (((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f).f 0 ⊗ₘ
        ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map g).f 0) ≫
        ((singleObjXSelf (.up ℤ) 0 V).hom ⊗ₘ (singleObjXSelf (.up ℤ) 0 V).hom) ≫
          μ ≫ (singleObjXSelf (.up ℤ) 0 V).inv := by
  have ht := HomologicalComplex.ι_mapBifunctorMap (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
    (f₁ := (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f)
    (f₂ := (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map g) 0 0 0 rfl
  simpa only [HomologicalComplex.comp_f, ← MonoidalCategory.tensorHom_def_assoc, Category.assoc,
    singleRawMul_ι] using ht =≫ (singleRawMul μ).f 0

/-- An actual multiplication-compatible module map preserves the lifted single products. -/
theorem singleRawMul_map {V W : ModuleCat R} (μV : V ⊗ V ⟶ V) (μW : W ⊗ W ⟶ W)
    (f : V ⟶ W) (hf : μV ≫ f = (f ⊗ₘ f) ≫ μW) :
    singleRawMul μV ≫ (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f =
      (((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f) ⊗ₘ
        ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f)) ≫ singleRawMul μW := by
  apply HomologicalComplex.hom_f_injective
  funext n
  simp only [HomologicalComplex.comp_f]
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro p q hpq
  have ht : ιTensorObj (S₀ V) (S₀ V) p q n hpq ≫
      ((((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f) ⊗ₘ
        ((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f)).f n) =
      ((((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f).f p) ⊗ₘ
        (((HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f).f q)) ≫
          ιTensorObj (S₀ W) (S₀ W) p q n hpq := by
    simpa only [← MonoidalCategory.tensorHom_def_assoc] using
      (HomologicalComplex.ι_mapBifunctorMap (F := curriedTensor (ModuleCat R))
        (c := ComplexShape.up ℤ)
        (f₁ := (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f)
        (f₂ := (HomologicalComplex.single (ModuleCat R) (.up ℤ) 0).map f) p q n hpq)
  have ht' := ht =≫ (singleRawMul μW).f n
  simp only [Category.assoc] at ht'
  rw [ht']
  simp only [singleRawMul, singleRawMulComponent, Category.assoc,
    HomologicalComplex.ι_mapBifunctorDesc_assoc, HomologicalComplex.ι_mapBifunctorDesc]
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst p
      subst q
      have hn : n = 0 := by have h' : (0 : ℤ) + 0 = n := hpq; omega
      subst n
      simpa only [singleRawMulFamily, dif_pos rfl, single_map_f_self, Category.assoc,
        tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id] using
        (((((singleObjXSelf (.up ℤ) 0 V).hom ⊗ₘ
          (singleObjXSelf (.up ℤ) 0 V).hom) ≫= hf) =≫ (singleObjXSelf (.up ℤ) 0 W).inv))
    · simp only [singleRawMulFamily, dif_pos hp, dif_neg hq, zero_comp, comp_zero]
  · simp only [singleRawMulFamily, dif_neg hp, zero_comp, comp_zero]

end CochainComplex
