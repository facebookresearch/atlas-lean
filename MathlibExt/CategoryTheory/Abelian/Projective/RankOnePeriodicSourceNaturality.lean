/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicPeriodicity
public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicYonedaPowers

/-!
# Naturality of actual periodic generators under original resolution maps

A native augmented resolution morphism whose original degree-zero and
degree-one coordinates have the same scalar intertwines the two actual
Yoneda generators. The native higher period maps are consequently natural
under the original source map. The two scalar differential values may
differ; no generator-comparison square is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A B : ModuleCat.{u} R} (P : ProjectiveResolution A) (Q : ProjectiveResolution B)
variable (a b : R) (eP : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (eQ : ∀ n : ℕ, Q.complex.X n ≅ regular R)
variable (heP : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (eP n).hom =
  (eP (n + 1)).hom ≫ scalarMap a)
variable (heQ : ∀ n : ℕ, Q.complex.d (n + 1) n ≫ (eQ n).hom =
  (eQ (n + 1)).hom ≫ scalarMap b)
variable {f : A ⟶ B} (φ : ProjectiveResolution.Hom P Q f) (c : R)
variable (h₀ : φ.hom.f 0 ≫ (eQ 0).hom = (eP 0).hom ≫ scalarMap c)
variable (h₁ : φ.hom.f 1 ≫ (eQ 1).hom = (eP 1).hom ≫ scalarMap c)

/-- The actual native augmentation morphism gives the original scalar quotient square. -/
theorem source_quotient : quotient P eP ≫ f = scalarMap c ≫ quotient Q eQ := by
  apply (cancel_epi (eP 0).hom).1
  rw [← Category.assoc, augmentation_quotient,
    ← φ.hom_f_zero_comp_π_f_zero, Category.assoc,
    ← augmentation_quotient Q eQ, ← Category.assoc, h₀, Category.assoc]

/-- The actual source and coefficient Yoneda actions intertwine the computed generators. -/
theorem yonedaUnit_source_naturality :
    (yonedaUnit P a eP heP).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (yonedaUnit Q b eQ heQ) (zero_add 1) := by
  have hleft := P.extMk_comp_mk₀ ((eP 1).hom ≫ quotient P eP) 2 rfl
    (unitTerm_closed P a eP heP) f
  have hright := CategoryTheory.ProjectiveResolution.mk₀_comp_extMk
    (R := Q) ((eQ 1).hom ≫ quotient Q eQ) 2 rfl
    (unitTerm_closed Q b eQ heQ) φ
  have hrep : ((eP 1).hom ≫ quotient P eP) ≫ f =
      φ.hom.f 1 ≫ ((eQ 1).hom ≫ quotient Q eQ) := by
    rw [Category.assoc, source_quotient P Q eP eQ φ c h₀, ← Category.assoc,
      ← h₁, Category.assoc]
  rw [yonedaUnit_eq_extMk, yonedaUnit_eq_extMk, hleft, hright, hrep]

/-- Higher native period maps commute with the original source map. -/
theorem periodMap_source_naturality (M : ModuleCat.{u} R) (n : ℕ)
    (α : Ext.{w} B M (n + 1)) :
    (Ext.mk₀ f).comp (periodMap Q b eQ heQ M n α) (zero_add (n + 2)) =
      periodMap P a eP heP M n ((Ext.mk₀ f).comp α (zero_add (n + 1))) := by
  change (Ext.mk₀ f).comp ((yonedaUnit Q b eQ heQ).comp α (by omega)) (by omega) =
    (yonedaUnit P a eP heP).comp ((Ext.mk₀ f).comp α (by omega)) (by omega)
  calc
    _ = ((Ext.mk₀ f).comp (yonedaUnit Q b eQ heQ) (zero_add 1)).comp α (by omega) :=
      (Ext.comp_assoc _ _ _ (zero_add 1) (by omega) (by omega)).symm
    _ = ((yonedaUnit P a eP heP).comp (Ext.mk₀ f) (add_zero 1)).comp α (by omega) := by
      rw [← yonedaUnit_source_naturality P Q a b eP eQ heP heQ φ c h₀ h₁]
    _ = _ := Ext.comp_assoc _ _ _ (add_zero 1) (zero_add (n + 1)) (by omega)

/-- The same original resolution morphism intertwines every actual power of the two units. -/
theorem yonedaPower_source_naturality (n : ℕ) :
    (yonedaPower P a eP heP n).comp (Ext.mk₀ f) (add_zero n) =
      (Ext.mk₀ f).comp (yonedaPower Q b eQ heQ n) (zero_add n) := by
  induction n with
  | zero =>
    rw [yonedaPower_zero, yonedaPower_zero, Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ n ih =>
    rw [yonedaPower_succ, yonedaPower_succ]
    calc
      _ = (yonedaUnit P a eP heP).comp
          ((yonedaPower P a eP heP n).comp (Ext.mk₀ f) (add_zero n)) (by omega) :=
        Ext.comp_assoc _ _ _ (by omega) (add_zero n) (by omega)
      _ = (yonedaUnit P a eP heP).comp
          ((Ext.mk₀ f).comp (yonedaPower Q b eQ heQ n) (zero_add n)) (by omega) := by
        rw [ih]
      _ = ((yonedaUnit P a eP heP).comp (Ext.mk₀ f) (add_zero 1)).comp
          (yonedaPower Q b eQ heQ n) (by omega) :=
        (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega)).symm
      _ = ((Ext.mk₀ f).comp (yonedaUnit Q b eQ heQ) (zero_add 1)).comp
          (yonedaPower Q b eQ heQ n) (by omega) := by
        rw [yonedaUnit_source_naturality P Q a b eP eQ heP heQ φ c h₀ h₁]
      _ = _ := Ext.comp_assoc _ _ _ (zero_add 1) (by omega) (by omega)

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
