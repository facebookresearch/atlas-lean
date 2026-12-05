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

An actual native short exact self extension with projective middle and zero ordinary
precomposition on its left arrow supplies successive additive bijections. Iterating
them identifies each graded piece with its actual degree-zero Ext group. The image of
a degree-zero coefficient is computed as that coefficient times the native extension
class power in the independently defined DirectSum ring.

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
variable (hf : ∀ f : P ⟶ X, i ≫ f = 0)

/-- Every graded self Ext group is additively identified with its actual degree-zero
group by the successive bijections earned from the supplied self extension. -/
noncomputable def selfExtensionPowerAddEquiv :
    (n : ℕ) → Ext.{w} X X 0 ≃+ Ext.{w} X X n
  | 0 => AddEquiv.refl _
  | n + 1 =>
    (selfExtensionPowerAddEquiv i p w₀ hS hf n).trans
      (AddEquiv.ofBijective (hS.extClass.precomp X (add_comm 1 n))
        (extClass_precomp_bijective_of_projective_middle hS X hf n))

/-- The successor step is actual precomposition with the native extension class. -/
@[simp]
theorem selfExtensionPowerAddEquiv_succ_apply (n : ℕ) (x : Ext.{w} X X 0) :
    selfExtensionPowerAddEquiv i p w₀ hS hf (n + 1) x =
      hS.extClass.comp (selfExtensionPowerAddEquiv i p w₀ hS hf n x) (add_comm 1 n) := rfl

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
    apply DirectSum.of_injective (fun k : ℕ => Ext.{w} X X k) n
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
      apply DirectSum.of_injective (fun k : ℕ => Ext.{w} X X k) n
      simpa only [of_selfExtensionPowerAddEquiv] using hx₀
    apply (selfExtensionPowerAddEquiv i p w₀ hS hf n).injective
    exact hx.symm.trans ((selfExtensionPowerAddEquiv i p w₀ hS hf n).apply_symm_apply x).symm

end CategoryTheory.Abelian.Ext
