/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.GradedRing
import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveClassPrecomposition

/-!
# Powers from an actual self extension with projective middle

An actual native short exact self extension with projective middle supplies successive
additive bijections in positive degrees for every target. When actual ordinary maps
from the middle object to the target kill the left arrow, this extends to coordinates
from Hom into every Ext degree. For the self target, a degree-zero coefficient maps
to that coefficient times the extension-class power in the native DirectSum ring.

This construction uses native Ext composition and exactness. It assumes neither a
periodic resolution nor a polynomial-algebra identification.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X P : C} (i : X ⟶ P) (p : P ⟶ X) (w₀ : i ≫ p = 0)
variable (hS : (ShortComplex.mk i p w₀).ShortExact) [Projective P]

section GeneralTarget

variable (Y : C)

/-- Every positive Ext group has coordinates in degree one from actual extension-class
precomposition. No condition on ordinary maps from the projective middle is required. -/
noncomputable def selfExtensionPositiveAddEquiv :
    (n : ℕ) → Ext.{w} X Y 1 ≃+ Ext.{w} X Y (n + 1)
  | 0 => AddEquiv.refl _
  | n + 1 =>
    (selfExtensionPositiveAddEquiv i p w₀ hS Y n).trans
      (AddEquiv.ofBijective (hS.extClass.precomp Y (add_comm 1 (n + 1)))
        (extClass_precomp_bijective_of_projective_middle_pos hS Y n))

/-- Positive coordinates advance by composition with the actual extension class. -/
@[simp]
theorem selfExtensionPositiveAddEquiv_succ_apply (n : ℕ) (x : Ext.{w} X Y 1) :
    selfExtensionPositiveAddEquiv i p w₀ hS Y (n + 1) x =
      hS.extClass.comp (selfExtensionPositiveAddEquiv i p w₀ hS Y n x)
        (add_comm 1 (n + 1)) := rfl

variable {Y} (hf : ∀ f : P ⟶ Y, i ≫ f = 0)

/-- Each Ext group into an arbitrary target has degree-zero coordinates when all
actual ordinary maps from the middle object to that target kill the left arrow. -/
noncomputable def selfExtensionPowerAddEquiv :
    (n : ℕ) → Ext.{w} X Y 0 ≃+ Ext.{w} X Y n
  | 0 => AddEquiv.refl _
  | n + 1 =>
    (selfExtensionPowerAddEquiv i p w₀ hS hf n).trans
      (AddEquiv.ofBijective (hS.extClass.precomp Y (add_comm 1 n))
        (extClass_precomp_bijective_of_projective_middle hS Y hf n))

/-- The successor step is actual precomposition with the native extension class. -/
@[simp]
theorem selfExtensionPowerAddEquiv_succ_apply (n : ℕ) (x : Ext.{w} X Y 0) :
    selfExtensionPowerAddEquiv i p w₀ hS hf (n + 1) x =
      hS.extClass.comp (selfExtensionPowerAddEquiv i p w₀ hS hf n x) (add_comm 1 n) := rfl

/-- The actual ordinary Hom group gives coordinates for every Ext degree. The source
Hom universe and the supplied Ext carrier universe stay independent. -/
noncomputable def selfExtensionHomAddEquiv (n : ℕ) : (X ⟶ Y) ≃+ Ext.{w} X Y n :=
  (addEquiv₀ : Ext.{w} X Y 0 ≃+ (X ⟶ Y)).symm.trans
    (selfExtensionPowerAddEquiv i p w₀ hS hf n)

/-- The coordinate map begins with the native degree-zero class of the ordinary map. -/
@[simp]
theorem selfExtensionHomAddEquiv_zero_apply (f : X ⟶ Y) :
    selfExtensionHomAddEquiv i p w₀ hS hf 0 f = mk₀ f := by
  simpa only [selfExtensionHomAddEquiv, selfExtensionPowerAddEquiv,
    AddEquiv.trans_apply, AddEquiv.refl_apply] using (addEquiv₀_symm_apply f)

/-- Hom coordinates advance by actual extension-class composition. This does not
assert that ordinary endomorphisms commute with the extension class. -/
@[simp]
theorem selfExtensionHomAddEquiv_succ_apply (n : ℕ) (f : X ⟶ Y) :
    selfExtensionHomAddEquiv i p w₀ hS hf (n + 1) f =
      hS.extClass.comp (selfExtensionHomAddEquiv i p w₀ hS hf n f) (add_comm 1 n) := rfl

end GeneralTarget

variable (hf : ∀ f : P ⟶ X, i ≫ f = 0)

/-- A degree-zero coefficient maps to that coefficient times the actual homogeneous
extension-class power. The coefficient is on the left in native End ring order. -/
theorem of_selfExtensionPowerAddEquiv (n : ℕ) (x : Ext.{w} X X 0) :
    DirectSum.of (fun k : ℕ => Ext.{w} X X k) n
        (selfExtensionPowerAddEquiv i p w₀ hS hf n x) =
      DirectSum.of (fun k : ℕ => Ext.{w} X X k) 0 x *
        (DirectSum.of (fun k : ℕ => Ext.{w} X X k) 1 hS.extClass) ^ n := by
  induction n with
  | zero => simp only [selfExtensionPowerAddEquiv, AddEquiv.refl_apply, pow_zero, mul_one]
  | succ n ih =>
    rw [selfExtensionPowerAddEquiv_succ_apply, pow_succ, ← mul_assoc, ← ih,
      DirectSum.of_mul_of]
    rfl

/-- The actual homogeneous extension class is not nilpotent when the object has a
nonzero ordinary identity map. Nonvanishing follows from the earned additive
bijections and the native homogeneous injection. -/
theorem selfExtensionClass_pow_ne_zero (hX : (𝟙 X) ≠ 0) (n : ℕ) :
    (DirectSum.of (fun k : ℕ => Ext.{w} X X k) 1 hS.extClass) ^ n ≠ 0 := by
  intro hpow
  have himage : selfExtensionPowerAddEquiv i p w₀ hS hf n (mk₀ (𝟙 X)) = 0 := by
    apply DirectSum.of_injective (β := fun k : ℕ => Ext.{w} X X k) n
    rw [of_selfExtensionPowerAddEquiv, hpow, mul_zero, map_zero]
  have hunit : mk₀ (𝟙 X) = 0 :=
    (selfExtensionPowerAddEquiv i p w₀ hS hf n).injective
      (himage.trans (selfExtensionPowerAddEquiv i p w₀ hS hf n).map_zero.symm)
  exact hX (mk₀_eq_zero_iff.mp hunit)

/-- Every homogeneous Ext class is the image of a unique actual degree-zero
coefficient under the extension-class power map. -/
theorem existsUnique_degreeZeroCoefficient (n : ℕ) (x : Ext.{w} X X n) :
    ∃! x₀ : Ext.{w} X X 0,
      DirectSum.of (fun k : ℕ => Ext.{w} X X k) n x =
        DirectSum.of (fun k : ℕ => Ext.{w} X X k) 0 x₀ *
          (DirectSum.of (fun k : ℕ => Ext.{w} X X k) 1 hS.extClass) ^ n := by
  refine ⟨(selfExtensionPowerAddEquiv i p w₀ hS hf n).symm x, ?_, ?_⟩
  · rw [← of_selfExtensionPowerAddEquiv, AddEquiv.apply_symm_apply]
  · intro x₀ hx₀
    have hx : x = selfExtensionPowerAddEquiv i p w₀ hS hf n x₀ := by
      apply DirectSum.of_injective (β := fun k : ℕ => Ext.{w} X X k) n
      simpa only [of_selfExtensionPowerAddEquiv] using hx₀
    apply (selfExtensionPowerAddEquiv i p w₀ hS hf n).injective
    exact hx.symm.trans ((selfExtensionPowerAddEquiv i p w₀ hS hf n).apply_symm_apply x).symm

end CategoryTheory.Abelian.Ext
