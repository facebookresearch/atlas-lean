/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicHomotopyNormalForm
public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicYonedaPowers

/-!
# Generator and product naturality for arbitrary original periodic maps

The native constant-scalar normal form is constructed from any given
augmented morphism of two rank-one resolutions with the same scalar.
Native projective Ext source and coefficient formulas prove generator
naturality directly. Native associativity then proves naturality of every
actual power. No constant-coordinate or generator-square premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable [HasExt.{w} (ModuleCat.{u} R)]
variable {A B : ModuleCat.{u} R} (P : ProjectiveResolution A) (Q : ProjectiveResolution B)
variable (a : R) (eP : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (eQ : ∀ n : ℕ, Q.complex.X n ≅ regular R)
variable (heP : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (eP n).hom =
  (eP (n + 1)).hom ≫ scalarMap a)
variable (heQ : ∀ n : ℕ, Q.complex.d (n + 1) n ≫ (eQ n).hom =
  (eQ (n + 1)).hom ≫ scalarMap a)
variable {f : A ⟶ B} (φ : ProjectiveResolution.Hom P Q f)

/-- The actual native normal form has the original degree-zero quotient square. -/
theorem anySource_quotient : quotient P eP ≫ f =
    scalarMap (mapCoordinate P Q eP eQ φ 0) ≫ quotient Q eQ := by
  have h := congrArg (fun ψ => ψ.f 0)
    (normalFormHom P Q a eP eQ heP heQ φ).hom_comp_π
  simp only [HomologicalComplex.comp_f, normalFormHom_hom, normalChainMap_f,
    ChainComplex.single₀_map_f_zero] at h
  apply (cancel_epi (eP 0).hom).1
  calc
    _ = P.π.f 0 ≫ f := by rw [← Category.assoc, augmentation_quotient]
    _ = normalTerm P Q eP eQ (mapCoordinate P Q eP eQ φ 0) 0 ≫ Q.π.f 0 := h.symm
    _ = _ := by
      rw [← augmentation_quotient Q eQ]
      simp only [normalTerm, Category.assoc, Iso.inv_hom_id_assoc]

/-- Native Ext formulas give generator naturality for the actual original source map. -/
theorem yonedaUnit_anySource_naturality :
    (yonedaUnit P a eP heP).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (yonedaUnit Q a eQ heQ) (zero_add 1) := by
  let ψ := normalFormHom P Q a eP eQ heP heQ φ
  have hleft := P.extMk_comp_mk₀ ((eP 1).hom ≫ quotient P eP) 2 rfl
    (unitTerm_closed P a eP heP) f
  have hright := CategoryTheory.ProjectiveResolution.mk₀_comp_extMk
    (R := Q) ((eQ 1).hom ≫ quotient Q eQ) 2 rfl
    (unitTerm_closed Q a eQ heQ) ψ
  have hrep : ((eP 1).hom ≫ quotient P eP) ≫ f =
      ψ.hom.f 1 ≫ ((eQ 1).hom ≫ quotient Q eQ) := by
    rw [Category.assoc, anySource_quotient P Q a eP eQ heP heQ φ]
    simp only [ψ, normalFormHom_hom, normalChainMap_f, normalTerm,
      Category.assoc, Iso.inv_hom_id_assoc]
  rw [yonedaUnit_eq_extMk, yonedaUnit_eq_extMk, hleft, hright, hrep]

/-- Every actual higher power is natural for the original morphism, independently of its lift. -/
theorem yonedaPower_anySource_naturality (n : ℕ) :
    (yonedaPower P a eP heP n).comp (Ext.mk₀ f) (add_zero n) =
      (Ext.mk₀ f).comp (yonedaPower Q a eQ heQ n) (zero_add n) := by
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
          ((Ext.mk₀ f).comp (yonedaPower Q a eQ heQ n) (zero_add n)) (by omega) := by rw [ih]
      _ = ((yonedaUnit P a eP heP).comp (Ext.mk₀ f) (add_zero 1)).comp
          (yonedaPower Q a eQ heQ n) (by omega) :=
        (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega)).symm
      _ = ((Ext.mk₀ f).comp (yonedaUnit Q a eQ heQ) (zero_add 1)).comp
          (yonedaPower Q a eQ heQ n) (by omega) := by
        rw [yonedaUnit_anySource_naturality P Q a eP eQ heP heQ φ]
      _ = _ := Ext.comp_assoc _ _ _ (zero_add 1) (by omega) (by omega)

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
