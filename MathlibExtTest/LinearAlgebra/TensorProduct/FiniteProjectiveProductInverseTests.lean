/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveLimits
import Mathlib.Data.Fin.VecNotation
import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture

/-!
# Explicit finite-projective inverse and joint-map clients

The coefficient is ℤ² with its actual coordinate presentation. The
product factors are the nonflat characteristic-two polynomial module.
An everywhere-supported family is reconstructed by the two real dual
coordinates. A shear of ℤ² and polynomial substitution act simultaneously
on the canonical product comparison and its earned inverse.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open Module TensorProduct

namespace MathlibExtTest.FiniteProjectiveProductInverse

abbrev U := Fin 2 → ℤ
abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev Ucat := ModuleCat.of ℤ U

def e0 : U := Pi.single 0 1
def e1 : U := Pi.single 1 1

def coordinates : Module.FiniteDualBasis (R := ℤ) (M := U) where
  width := 2
  vector j := Pi.single j 1
  coordinate := LinearMap.id
  reconstruct x := by
    ext j
    simp [Fin.sum_univ_two, Pi.single_apply]

def shear : U →ₗ[ℤ] U where
  toFun x := ![x 0 + x 1, x 1]
  map_add' x y := by ext j; fin_cases j <;> simp <;> abel
  map_smul' r x := by ext j; fin_cases j <;> simp [smul_add]

abbrev substitute : P →ₗ[ℤ] P :=
  NegativeCyclicCompletionFixture.substitution.toLinearMap

def family : ℕ → U ⊗[ℤ] P :=
  fun i => e0 ⊗ₜ[ℤ] ((Polynomial.X : P) ^ i) +
    e1 ⊗ₜ[ℤ] ((Polynomial.X : P) ^ (i + 1))

def actualInverse : U ⊗[ℤ] (ℕ → P) :=
  (TensorProduct.piRightFiniteFactor ℤ (fun _ : ℕ => P) U).symm family

def explicitInverse : U ⊗[ℤ] (ℕ → P) :=
  e0 ⊗ₜ[ℤ] (fun i => (Polynomial.X : P) ^ i) +
    e1 ⊗ₜ[ℤ] (fun i => (Polynomial.X : P) ^ (i + 1))

theorem read_zero (i : ℕ) :
    TensorProduct.FiniteProjective.read coordinates (fun _ : ℕ => P) 0 i (family i) =
      (Polynomial.X : P) ^ i := by
  simp [family, coordinates, e0, e1, Module.FiniteDualBasis.coefficient,
    TensorProduct.FiniteProjective.read_tmul]

theorem read_one (i : ℕ) :
    TensorProduct.FiniteProjective.read coordinates (fun _ : ℕ => P) 1 i (family i) =
      (Polynomial.X : P) ^ (i + 1) := by
  simp [family, coordinates, e0, e1, Module.FiniteDualBasis.coefficient,
    TensorProduct.FiniteProjective.read_tmul]

theorem inverse_formula : actualInverse = explicitInverse := by
  have h := LinearMap.congr_fun
    (TensorProduct.FiniteProjective.canonical_inverse_formula coordinates (fun _ : ℕ => P)) family
  change actualInverse = _ at h
  rw [h, TensorProduct.FiniteProjective.inverse_apply]
  simp only [coordinates, Fin.sum_univ_two, read_zero, read_one]
  rfl

theorem inverse_reads_family :
    TensorProduct.piRightHom ℤ ℤ U (fun _ : ℕ => P) actualInverse = family :=
  (TensorProduct.piRightFiniteFactor ℤ (fun _ : ℕ => P) U).apply_symm_apply family

def changedFamily : ℕ → U ⊗[ℤ] P :=
  LinearMap.piMap (fun _ : ℕ => TensorProduct.map shear substitute) family

theorem changed_inverse_square :
    TensorProduct.map shear (LinearMap.piMap (fun _ : ℕ => substitute)) actualInverse =
      (TensorProduct.piRightFiniteFactor ℤ (fun _ : ℕ => P) U).symm changedFamily :=
  TensorProduct.piRightFiniteFactor_inverse_naturality shear
    (fun _ : ℕ => substitute) family

theorem changed_zero :
    changedFamily 0 = e0 ⊗ₜ[ℤ] (1 : P) +
      (e0 + e1) ⊗ₜ[ℤ] ((Polynomial.X : P) ^ 2 + Polynomial.X) := by
  have he0 : shear e0 = e0 := by ext j; fin_cases j <;> simp [shear, e0]
  have he1 : shear e1 = e0 + e1 := by
    ext j; fin_cases j <;> simp [shear, e0, e1]
  simp [changedFamily, family, TensorProduct.map_tmul, he0, he1,
    substitute, NegativeCyclicCompletionFixture.substitution]

theorem shear_nonidentity : shear ≠ LinearMap.id := by
  intro h
  have hh := congrArg (fun a : U →ₗ[ℤ] U => a e1 0) h
  norm_num [shear, e1] at hh

example : ¬ Module.Flat ℤ P := NegativeCyclicCompletionFixture.polynomial_nonflat
example : shear ≠ LinearMap.id := shear_nonidentity
example : actualInverse = explicitInverse := inverse_formula
example : TensorProduct.piRightHom ℤ ℤ U (fun _ : ℕ => P) actualInverse = family :=
  inverse_reads_family
example : changedFamily 0 = e0 ⊗ₜ[ℤ] (1 : P) +
    (e0 + e1) ⊗ₜ[ℤ] ((Polynomial.X : P) ^ 2 + Polynomial.X) := changed_zero

example : IsIso (piComparison ((ModuleCat.tensorBifunctorAt ℤ).obj Ucat)
    (fun _ : ℕ => NegativeCyclicCompletionFixture.torsion)) := inferInstance

example : PreservesLimitsOfShape (Discrete ℕ)
    ((ModuleCat.tensorBifunctorAt ℤ).obj Ucat) := inferInstance

example : PreservesLimitsOfShape ℕᵒᵖ
    ((ModuleCat.tensorBifunctorAt ℤ).obj Ucat) := inferInstance

end MathlibExtTest.FiniteProjectiveProductInverse
