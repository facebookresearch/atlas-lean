/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveAdjunctionComputations

/-!
# Ext maps at a specified mapped projective resolution

When an additive adjunction maps a specified source resolution to a
projective resolution, its unit and the computed Ext adjunction give a
map on Ext with that source. The map applies the left adjoint to the
original resolution cocycle. It is natural in the coefficient object,
without global exactness of the left adjoint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w₁ w₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] [HasExt.{w₁} C] [HasExt.{w₂} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  (adj : F ⊣ G) {X : C}

/-- Apply the left adjoint to Ext using the specified source resolution and its mapped augmentation. -/
def mapExtAtProjectiveResolution (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    (Y : C) (n : ℕ) : Ext.{w₁} X Y n →+ Ext.{w₂} (F.obj X) (F.obj Y) n :=
  (extEquivAtProjectiveResolution adj P hprojective haugmentation (F.obj Y) n).symm.toAddMonoidHom.comp
    ((Ext.mk₀ (adj.unit.app Y)).postcomp X (add_zero n))

/-- The computed Ext map applies the functor to the original closed resolution component. -/
theorem mapExtAtProjectiveResolution_extMk (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    {Y : C} (n : ℕ) (f : P.complex.X n ⟶ Y)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    mapExtAtProjectiveResolution adj P hprojective haugmentation Y n (P.extMk f (n + 1) rfl hf) =
      (F.mapProjectiveResolutionAt P hprojective haugmentation).extMk (F.map f) (n + 1) rfl (by
        rw [← F.map_comp, hf, F.map_zero]) := by
  apply (extEquivAtProjectiveResolution adj P hprojective haugmentation (F.obj Y) n).injective
  simp only [mapExtAtProjectiveResolution, AddMonoidHom.comp_apply, AddEquiv.apply_symm_apply]
  rw [ProjectiveResolution.extMk_comp_mk₀, extEquivAtProjectiveResolution_extMk]
  have h : adj.homEquiv (P.complex.X n) (F.obj Y) (F.map f) = f ≫ adj.unit.app Y := by
    simpa only [Category.comp_id, Adjunction.homEquiv_unit, Functor.map_id, Category.comp_id] using
      adj.homEquiv_naturality_left f (𝟙 (F.obj Y))
  rw [h]

/-- Coefficient morphisms commute with the source-specific nonexact Ext map. -/
theorem mapExtAtProjectiveResolution_coefficient (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    {Y Y' : C} (g : Y ⟶ Y') (n : ℕ) (a : Ext.{w₁} X Y n) :
    mapExtAtProjectiveResolution adj P hprojective haugmentation Y' n
        (a.comp (Ext.mk₀ g) (add_zero n)) =
      (mapExtAtProjectiveResolution adj P hprojective haugmentation Y n a).comp
        (Ext.mk₀ (F.map g)) (add_zero n) := by
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective a (n + 1) rfl
  rw [ProjectiveResolution.extMk_comp_mk₀, mapExtAtProjectiveResolution_extMk,
    mapExtAtProjectiveResolution_extMk, ProjectiveResolution.extMk_comp_mk₀, F.map_comp]

/-- Mapping an integral adjoint class and applying the counit recovers the original class. -/
theorem mapExtAtProjectiveResolution_counit (P : ProjectiveResolution X)
    (hprojective : ∀ n : ℕ, Projective (F.obj (P.complex.X n)))
    (haugmentation : QuasiIso
      ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X))
    (Y : D) (n : ℕ) (a : Ext.{w₂} (F.obj X) Y n) :
    (mapExtAtProjectiveResolution adj P hprojective haugmentation (G.obj Y) n
        (extEquivAtProjectiveResolution adj P hprojective haugmentation Y n a)).comp
      (Ext.mk₀ (adj.counit.app Y)) (add_zero n) = a := by
  apply (extEquivAtProjectiveResolution adj P hprojective haugmentation Y n).injective
  rw [extEquivAtProjectiveResolution_coefficient]
  simp only [mapExtAtProjectiveResolution, AddMonoidHom.comp_apply, AddEquiv.apply_symm_apply]
  change ((extEquivAtProjectiveResolution adj P hprojective haugmentation Y n a).comp
      (Ext.mk₀ (adj.unit.app (G.obj Y))) (add_zero n)).comp
        (Ext.mk₀ (G.map (adj.counit.app Y))) (add_zero n) = _
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    adj.right_triangle_components, Ext.comp_mk₀_id]

end CategoryTheory.Adjunction
