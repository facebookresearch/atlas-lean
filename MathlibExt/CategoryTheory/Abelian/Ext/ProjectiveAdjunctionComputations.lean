/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveAdjunction
public import MathlibExt.CategoryTheory.Abelian.Projective.MapAtHom
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Computing a source-specific Ext adjunction on resolution cocycles

The adjunction at one mapped projective resolution sends the original
resolution cocycle to its adjoint component. The cycle equation follows
from the adjunction's source naturality. These formulas concern the
specified mapped resolution and do not require global exactness of the
left adjoint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasExt.{w₁} C] [HasExt.{w₂} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {X : C}

/-- The adjoint component is closed whenever the original mapped-resolution component is closed. -/
theorem projectiveAdjointComponent_cycle (P : ProjectiveResolution X) (Y : D) (n : ℕ)
    (f : F.obj (P.complex.X n) ⟶ Y)
    (hf : F.map (P.complex.d (n + 1) n) ≫ f = 0) :
    P.complex.d (n + 1) n ≫ adj.homEquiv (P.complex.X n) Y f = 0 := by
  have h := congrArg (adj.homEquiv (P.complex.X (n + 1)) Y) hf
  rw [adj.homEquiv_naturality_left, Adjunction.homAddEquiv_zero] at h
  exact h

private theorem mappedCochainIso_inv_component (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X)) (n : ℕ) :
    ((mappedProjectiveCochainIso (F := F) P hprojective haugmentation).inv).f (-(n : ℤ)) ≫
        ((F.mapProjectiveResolutionAt P hprojective haugmentation).cochainComplexXIso
          (-(n : ℤ)) n rfl).hom =
      F.map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom := by
  let e := mappedProjectiveCochainIso (F := F) P hprojective haugmentation
  have h := Functor.mapHomologicalComplexExtendIso_hom_app_f F ComplexShape.embeddingDownNat
    P.complex n (-(n : ℤ)) rfl
  change e.hom.f (-(n : ℤ)) ≫ F.map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom =
    ((F.mapProjectiveResolutionAt P hprojective haugmentation).cochainComplexXIso
      (-(n : ℤ)) n rfl).hom at h
  apply (cancel_epi (e.hom.f (-(n : ℤ)))).1
  have hi := congrArg (fun f => f.f (-(n : ℤ))) e.hom_inv_id
  change e.hom.f (-(n : ℤ)) ≫ e.inv.f (-(n : ℤ)) = 𝟙 _ at hi
  rw [← Category.assoc, hi, Category.id_comp]
  exact h.symm

/-- The source-specific Ext comparison transposes the original projective-resolution cocycle. -/
theorem extEquivAtProjectiveResolution_extMk (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    (Y : D) (n : ℕ) (f : F.obj (P.complex.X n) ⟶ Y)
    (hf : F.map (P.complex.d (n + 1) n) ≫ f = 0) :
    extEquivAtProjectiveResolution adj P hprojective haugmentation Y n
        ((F.mapProjectiveResolutionAt P hprojective haugmentation).extMk f (n + 1) rfl hf) =
      P.extMk (adj.homEquiv (P.complex.X n) Y f) (n + 1) rfl
        (projectiveAdjointComponent_cycle adj P Y n f hf) := by
  let Q := F.mapProjectiveResolutionAt P hprojective haugmentation
  let e := mappedProjectiveCochainIso (F := F) P hprojective haugmentation
  let eY := (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app Y
  apply P.extAddEquivCohomologyClass.injective
  simp only [extEquivAtProjectiveResolution, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  change
    ((CohomologyClass.adjointEquiv adj (n : ℤ)
      ((CohomologyClass.mk (Cocycle.ofHom e.inv)).comp
        (Q.extEquivCohomologyClass (Q.extMk f (n + 1) rfl hf)) (zero_add (n : ℤ)))).comp
          (CohomologyClass.mk (Cocycle.ofHom eY.hom)) (add_zero (n : ℤ))) =
      P.extEquivCohomologyClass
        (P.extMk (adj.homEquiv (P.complex.X n) Y f) (n + 1) rfl
          (projectiveAdjointComponent_cycle adj P Y n f hf))
  rw [ProjectiveResolution.extEquivCohomologyClass_extMk,
    ProjectiveResolution.extEquivCohomologyClass_extMk,
    CohomologyClass.mk_ofHom_comp, CohomologyClass.adjointEquiv_mk,
    CohomologyClass.comp_mk_ofHom]
  apply congrArg CohomologyClass.mk
  apply Subtype.ext
  apply (Cochain.toSingleEquiv (show -(n : ℤ) + (n : ℤ) = 0 by omega)).injective
  simp only [Cochain.toSingleEquiv, Cocycle.toSingleMk, Cocycle.precomp, Cocycle.postcomp,
    Cocycle.adjointEquiv, Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Cochain.toSingleMk_v, Cochain.adjointEquiv_v, Category.assoc]
  change adj.homEquiv (P.cochainComplex.X (-(n : ℤ))) Y
      (e.inv.f (-(n : ℤ)) ≫ (Q.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f) =
    (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫
      adj.homEquiv (P.complex.X n) Y f
  have hcomp :
      e.inv.f (-(n : ℤ)) ≫ (Q.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f =
        F.map (P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f := by
    simpa only [Category.assoc] using congrArg (fun g => g ≫ f)
      (mappedCochainIso_inv_component (F := F) P hprojective haugmentation n)
  rw [hcomp]
  exact adj.homEquiv_naturality_left _ _

/-- Actual coefficient morphisms commute with the computed source-specific Ext adjunction. -/
theorem extEquivAtProjectiveResolution_coefficient (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    {Y Y' : D} (g : Y ⟶ Y') (n : ℕ) (a : Ext.{w₂} (F.obj X) Y n) :
    extEquivAtProjectiveResolution adj P hprojective haugmentation Y' n
        (a.comp (Ext.mk₀ g) (add_zero n)) =
      (extEquivAtProjectiveResolution adj P hprojective haugmentation Y n a).comp
        (Ext.mk₀ (G.map g)) (add_zero n) := by
  let Q := F.mapProjectiveResolutionAt P hprojective haugmentation
  obtain ⟨f, hf, rfl⟩ := Q.extMk_surjective a (n + 1) rfl
  rw [ProjectiveResolution.extMk_comp_mk₀,
    extEquivAtProjectiveResolution_extMk, extEquivAtProjectiveResolution_extMk,
    ProjectiveResolution.extMk_comp_mk₀, adj.homEquiv_naturality_right]

/-- An actual augmented source map commutes with the computed nonexact adjunction at both sources. -/
theorem extEquivAtProjectiveResolution_source {X' : C}
    (P' : ProjectiveResolution X') (P : ProjectiveResolution X)
    (hprojective' : ∀ n : ℕ, Projective (F.obj (P'.complex.X n)))
    (haugmentation' : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P'.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X'))
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    {f : X' ⟶ X} (φ : ProjectiveResolution.Hom P' P f)
    (Y : D) (n : ℕ) (a : Ext.{w₂} (F.obj X) Y n) :
    extEquivAtProjectiveResolution adj P' hprojective' haugmentation' Y n
        ((Ext.mk₀ (F.map f)).comp a (zero_add n)) =
      (Ext.mk₀ f).comp
        (extEquivAtProjectiveResolution adj P hprojective haugmentation Y n a) (zero_add n) := by
  let Q := F.mapProjectiveResolutionAt P hprojective haugmentation
  let φF := F.mapProjectiveResolutionAtHom P' P hprojective' haugmentation'
    hprojective haugmentation φ
  obtain ⟨g, hg, rfl⟩ := Q.extMk_surjective a (n + 1) rfl
  rw [ProjectiveResolution.mk₀_comp_extMk g (n + 1) rfl hg φF,
    extEquivAtProjectiveResolution_extMk, extEquivAtProjectiveResolution_extMk,
    ProjectiveResolution.mk₀_comp_extMk (adj.homEquiv (P.complex.X n) Y g) (n + 1) rfl
      (projectiveAdjointComponent_cycle adj P Y n g hg) φ]
  change P'.extMk (adj.homEquiv (P'.complex.X n) Y (F.map (φ.hom.f n) ≫ g))
      (n + 1) rfl _ =
    P'.extMk (φ.hom.f n ≫ adj.homEquiv (P.complex.X n) Y g) (n + 1) rfl _
  rw [adj.homEquiv_naturality_left]

end CategoryTheory.Adjunction
