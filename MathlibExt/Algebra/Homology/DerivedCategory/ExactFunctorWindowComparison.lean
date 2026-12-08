/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactDerivedStructuralAmplitude
public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindow

/-!
# Native window comparison for a t-exact triangulated functor

Structural amplitude [0,0] supplies the bounds needed for the native
truncation adjunctions. Their actual projection and inclusion maps give
the lower and upper comparisons. The native cohomology criteria prove
these maps invertible in every degree, hence in the derived category.
Their composite identifies P(τ≤b(τ≥a K)) with τ≤b(τ≥a P(K)), naturally
in K. No truncation interchange is assumed or implemented separately.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD

namespace DerivedCategory.ExactWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (P : DerivedCategory C ⥤ DerivedCategory D) [P.CommShift ℤ] [P.IsTriangulated]
  [StructuralAmplitude P 0 0]

private theorem image_GE (a : ℤ) (K : DerivedCategory C) :
    (P.obj ((TStructure.t.truncGE a).obj K)).IsGE a := by
  simpa using StructuralAmplitude.isGE_obj P 0 0 ((TStructure.t.truncGE a).obj K) a

private theorem image_LE (b : ℤ) (K : DerivedCategory C) :
    (P.obj ((TStructure.t.truncLE b).obj K)).IsLE b := by
  simpa using StructuralAmplitude.isLE_obj P 0 0 ((TStructure.t.truncLE b).obj K) b

/-- The actual native lower-truncation comparison, defined by projection factorization. -/
def geComparison (a : ℤ) (K : DerivedCategory C) :
    (TStructure.t.truncGE a).obj (P.obj K) ⟶ P.obj ((TStructure.t.truncGE a).obj K) := by
  letI := image_GE P a K
  exact TStructure.t.descTruncGE (P.map ((TStructure.t.truncGEπ a).app K)) a

@[reassoc]
theorem geComparison_factor (a : ℤ) (K : DerivedCategory C) :
    (TStructure.t.truncGEπ a).app (P.obj K) ≫ geComparison P a K =
      P.map ((TStructure.t.truncGEπ a).app K) := by
  letI := image_GE P a K
  exact TStructure.t.π_descTruncGE _ _

/-- The comparison is invertible by the actual cohomology maps of both projections. -/
instance geComparison_isIso (a : ℤ) (K : DerivedCategory C) : IsIso (geComparison P a K) := by
  rw [DerivedCategory.isIso_iff]
  intro q
  letI := image_GE P a K
  by_cases hq : q < a
  · have hS := DerivedCategory.isZero_of_isGE ((TStructure.t.truncGE a).obj (P.obj K)) a q hq
    have hT := DerivedCategory.isZero_of_isGE (P.obj ((TStructure.t.truncGE a).obj K)) a q hq
    rw [hS.eq_of_src _ (hS.iso hT).hom]
    infer_instance
  · letI : IsIso ((homologyFunctor D q).map ((TStructure.t.truncGEπ a).app (P.obj K))) :=
      FiniteWindow.lowerMap_isIso (𝟭 (DerivedCategory D)) 0 0 q a (P.obj K) (by omega)
    letI : IsIso ((homologyFunctor D q).map (P.map ((TStructure.t.truncGEπ a).app K))) :=
      FiniteWindow.lowerMap_isIso P 0 0 q a K (by omega)
    have h : (homologyFunctor D q).map ((TStructure.t.truncGEπ a).app (P.obj K)) ≫
        (homologyFunctor D q).map (geComparison P a K) =
      (homologyFunctor D q).map (P.map ((TStructure.t.truncGEπ a).app K)) := by
      rw [← Functor.map_comp, geComparison_factor]
    exact IsIso.of_isIso_fac_left h

@[reassoc]
theorem geComparison_naturality (a : ℤ) {K L : DerivedCategory C} (f : K ⟶ L) :
    (TStructure.t.truncGE a).map (P.map f) ≫ geComparison P a L =
      geComparison P a K ≫ P.map ((TStructure.t.truncGE a).map f) := by
  letI := image_GE P a L
  apply TStructure.t.from_truncGE_obj_ext
  rw [← Category.assoc, (TStructure.t.truncGEπ a).naturality, Category.assoc,
    geComparison_factor, ← Category.assoc, geComparison_factor,
    ← P.map_comp, (TStructure.t.truncGEπ a).naturality, P.map_comp]

/-- The actual native upper-truncation comparison, defined by inclusion factorization. -/
def leComparison (b : ℤ) (K : DerivedCategory C) :
    P.obj ((TStructure.t.truncLE b).obj K) ⟶ (TStructure.t.truncLE b).obj (P.obj K) := by
  letI := image_LE P b K
  exact TStructure.t.liftTruncLE (P.map ((TStructure.t.truncLEι b).app K)) b

@[reassoc]
theorem leComparison_factor (b : ℤ) (K : DerivedCategory C) :
    leComparison P b K ≫ (TStructure.t.truncLEι b).app (P.obj K) =
      P.map ((TStructure.t.truncLEι b).app K) := by
  letI := image_LE P b K
  exact TStructure.t.liftTruncLE_ι _ _

private theorem inclusion_isIso (b : ℤ) (K : DerivedCategory C) (q : ℤ) (hq : q ≤ b) :
    IsIso ((homologyFunctor D q).map (P.map ((TStructure.t.truncLEι b).app K))) := by
  let B := (TStructure.t.truncGT b).obj K
  letI : B.IsGE (b + 1) := by dsimp [B]; infer_instance
  letI : (P.obj B).IsGE (b + 1) := by
    simpa using StructuralAmplitude.isGE_obj P 0 0 B (b + 1)
  let Δ := P.mapTriangle.obj ((TStructure.t.triangleLEGT b).obj K)
  have hΔ : Δ ∈ distTriang _ := P.map_distinguished _ (TStructure.t.triangleLEGT_distinguished b K)
  have hz := DerivedCategory.isZero_of_isGE (P.obj B) (b + 1) q (by omega)
  have hz' := DerivedCategory.isZero_of_isGE (P.obj B) (b + 1) (q - 1) (by omega)
  letI : Epi ((homologyFunctor D q).map Δ.mor₁) :=
    (HomologySequence.epi_homologyMap_mor₁_iff Δ hΔ q).mpr (hz.eq_of_tgt _ _)
  letI : Mono ((homologyFunctor D q).map Δ.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff Δ hΔ (q - 1) q (by omega)).mpr (hz'.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

instance leComparison_isIso (b : ℤ) (K : DerivedCategory C) : IsIso (leComparison P b K) := by
  rw [DerivedCategory.isIso_iff]
  intro q
  letI := image_LE P b K
  by_cases hq : b < q
  · have hS := DerivedCategory.isZero_of_isLE (P.obj ((TStructure.t.truncLE b).obj K)) b q hq
    have hT := DerivedCategory.isZero_of_isLE ((TStructure.t.truncLE b).obj (P.obj K)) b q hq
    rw [hS.eq_of_src _ (hS.iso hT).hom]
    infer_instance
  · letI := inclusion_isIso P b K q (by omega)
    letI : IsIso ((homologyFunctor D q).map ((TStructure.t.truncLEι b).app (P.obj K))) :=
      inclusion_isIso (𝟭 (DerivedCategory D)) b (P.obj K) q (by omega)
    have h : (homologyFunctor D q).map (leComparison P b K) ≫
        (homologyFunctor D q).map ((TStructure.t.truncLEι b).app (P.obj K)) =
      (homologyFunctor D q).map (P.map ((TStructure.t.truncLEι b).app K)) := by
      rw [← Functor.map_comp, leComparison_factor]
    exact IsIso.of_isIso_fac_right h

@[reassoc]
theorem leComparison_naturality (b : ℤ) {K L : DerivedCategory C} (f : K ⟶ L) :
    P.map ((TStructure.t.truncLE b).map f) ≫ leComparison P b L =
      leComparison P b K ≫ (TStructure.t.truncLE b).map (P.map f) := by
  letI := image_LE P b K
  apply TStructure.t.to_truncLE_obj_ext
  rw [Category.assoc, leComparison_factor, ← P.map_comp,
    (TStructure.t.truncLEι b).naturality, P.map_comp,
    Category.assoc, (TStructure.t.truncLEι b).naturality,
    ← Category.assoc, leComparison_factor]

/-- The actual t-exact functor identifies the two native finite-window objects. -/
def windowIso (a b : ℤ) (K : DerivedCategory C) :
    P.obj ((FiniteWindow.window a b).obj K) ≅ (FiniteWindow.window a b).obj (P.obj K) :=
  asIso (leComparison P b ((TStructure.t.truncGE a).obj K)) ≪≫
    (TStructure.t.truncLE b).mapIso (asIso (geComparison P a K)).symm

/-- The actual window isomorphism retains the upper inclusion and lower inverse comparison. -/
@[reassoc]
theorem windowIso_inclusion (a b : ℤ) (K : DerivedCategory C) :
    (windowIso P a b K).hom ≫
        (TStructure.t.truncLEι b).app ((TStructure.t.truncGE a).obj (P.obj K)) =
      P.map ((TStructure.t.truncLEι b).app ((TStructure.t.truncGE a).obj K)) ≫
        (asIso (geComparison P a K)).inv := by
  dsimp only [windowIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [Category.assoc, (TStructure.t.truncLEι b).naturality,
    ← Category.assoc, leComparison_factor]

@[reassoc]
theorem projection_geComparison_inv (a : ℤ) (K : DerivedCategory C) :
    P.map ((TStructure.t.truncGEπ a).app K) ≫ (asIso (geComparison P a K)).inv =
      (TStructure.t.truncGEπ a).app (P.obj K) := by
  rw [← geComparison_factor, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem windowIso_naturality (a b : ℤ) {K L : DerivedCategory C} (f : K ⟶ L) :
    P.map ((FiniteWindow.window a b).map f) ≫ (windowIso P a b L).hom =
      (windowIso P a b K).hom ≫ (FiniteWindow.window a b).map (P.map f) := by
  have hg : P.map ((TStructure.t.truncGE a).map f) ≫ (asIso (geComparison P a L)).inv =
      (asIso (geComparison P a K)).inv ≫ (TStructure.t.truncGE a).map (P.map f) := by
    apply (cancel_mono (geComparison P a L)).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      geComparison_naturality, ← Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [windowIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, leComparison_naturality, Category.assoc, ← Functor.map_comp,
    hg, Functor.map_comp, ← Category.assoc]

section CoefficientTransformation

variable (Q : DerivedCategory C ⥤ DerivedCategory D) [Q.CommShift ℤ] [Q.IsTriangulated]
  [StructuralAmplitude Q 0 0] (τ : P ⟶ Q)

/-- Noninvertible coefficient transformations respect the actual lower comparison. -/
@[reassoc]
theorem geComparison_transformation (a : ℤ) (K : DerivedCategory C) :
    (TStructure.t.truncGE a).map (τ.app K) ≫ geComparison Q a K =
      geComparison P a K ≫ τ.app ((TStructure.t.truncGE a).obj K) := by
  letI := image_GE Q a K
  apply TStructure.t.from_truncGE_obj_ext
  rw [← Category.assoc, (TStructure.t.truncGEπ a).naturality, Category.assoc,
    geComparison_factor, ← Category.assoc, geComparison_factor, τ.naturality]

/-- The actual upper comparison also respects a noninvertible coefficient transformation. -/
@[reassoc]
theorem leComparison_transformation (b : ℤ) (K : DerivedCategory C) :
    τ.app ((TStructure.t.truncLE b).obj K) ≫ leComparison Q b K =
      leComparison P b K ≫ (TStructure.t.truncLE b).map (τ.app K) := by
  letI := image_LE P b K
  apply TStructure.t.to_truncLE_obj_ext
  rw [Category.assoc, leComparison_factor, Category.assoc,
    (TStructure.t.truncLEι b).naturality, ← Category.assoc, leComparison_factor,
    τ.naturality]

/-- The native finite-window object comparison retains arbitrary coefficient transformations. -/
@[reassoc]
theorem windowIso_transformation (a b : ℤ) (K : DerivedCategory C) :
    τ.app ((FiniteWindow.window a b).obj K) ≫ (windowIso Q a b K).hom =
      (windowIso P a b K).hom ≫ (FiniteWindow.window a b).map (τ.app K) := by
  have hg : τ.app ((TStructure.t.truncGE a).obj K) ≫ (asIso (geComparison Q a K)).inv =
      (asIso (geComparison P a K)).inv ≫ (TStructure.t.truncGE a).map (τ.app K) := by
    apply (cancel_mono (geComparison Q a K)).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      geComparison_transformation, ← Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [windowIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, leComparison_transformation, Category.assoc,
    ← Functor.map_comp, hg, Functor.map_comp, ← Category.assoc]

end CoefficientTransformation

end DerivedCategory.ExactWindow
