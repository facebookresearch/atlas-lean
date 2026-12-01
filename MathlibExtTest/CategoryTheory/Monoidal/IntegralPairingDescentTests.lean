/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.CategoryTheory.Monoidal.PairingDescentCoherence
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.ZMod.Basic

/-!
# Integral products and signed pairing descent

The alternating determinant on ℤ² has value 1 on the ordered standard basis and −1 after
swapping it. Reduction modulo 6 is an earned epic comparison, and the signed law descends
through its actual tensor projection to the modular determinant.
The unit product on ℤ supplies a nonzero associative triple product and real projection
squares. No product law or output comparison is supplied as an unproved certificate.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace IntegralPairingDescentTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev V : C := ModuleCat.of ℤ (ℤ × ℤ)

private def detBilinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => a.1 * b.2 - a.2 * b.1)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)
    (by intros; dsimp; ring)

private abbrev det : V ⊗ V ⟶ Z := ModuleCat.ofHom (TensorProduct.lift detBilinear)
private abbrev e₁ : V := (1, 0)
private abbrev e₂ : V := (0, 1)

private theorem det_swap : (β_ V V).hom ≫ det = (-1 : ℤ) • (det ≫ 𝟙 Z) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change det ((β_ V V).hom (a ⊗ₜ[ℤ] b)) = (-1 : ℤ) • det (a ⊗ₜ[ℤ] b)
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  change b.1 * a.2 - b.2 * a.1 = (-1 : ℤ) • (a.1 * b.2 - a.2 * b.1)
  simp only [neg_one_zsmul]
  ring

example : det.hom (e₁ ⊗ₜ[ℤ] e₂) = (1 : ℤ) := by
  rfl

example : ((β_ V V).hom ≫ det).hom (e₁ ⊗ₜ[ℤ] e₂) = (-1 : ℤ) := by
  change det ((β_ V V).hom (e₁ ⊗ₜ[ℤ] e₂)) = -1
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  rfl

example : ((β_ V V).hom ≫ det).hom (e₁ ⊗ₜ[ℤ] e₂) ≠ det.hom (e₁ ⊗ₜ[ℤ] e₂) := by
  change (-1 : ℤ) ≠ 1
  decide

private abbrev R := ZMod 6
private abbrev M : C := ModuleCat.of ℤ R
private abbrev VM : C := ModuleCat.of ℤ (R × R)

private abbrev redLinear : ℤ →ₗ[ℤ] R :=
  (Int.castRingHom R).toAddMonoidHom.toIntLinearMap
private abbrev red : Z ⟶ M := ModuleCat.ofHom redLinear
private abbrev quotient : V ⟶ VM := ModuleCat.ofHom (redLinear.prodMap redLinear)

private instance quotient_epi : Epi quotient := by
  apply (ModuleCat.epi_iff_surjective quotient).2
  intro v
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective v.2
  exact ⟨(x, y), Prod.ext hx hy⟩

private def detModRight (a : R × R) : (R × R) →+ R where
  toFun b := a.1 * b.2 - a.2 * b.1
  map_zero' := by simp
  map_add' b c := by dsimp; ring

private def detModBilinear : (R × R) →ₗ[ℤ] (R × R) →ₗ[ℤ] R :=
  ({ toFun := fun a => (detModRight a).toIntLinearMap
     map_zero' := by
       apply LinearMap.ext
       intro b
       change 0 * b.2 - 0 * b.1 = 0
       ring
     map_add' := by
       intro a b
       apply LinearMap.ext
       intro c
       change (a.1 + b.1) * c.2 - (a.2 + b.2) * c.1 =
         (a.1 * c.2 - a.2 * c.1) + (b.1 * c.2 - b.2 * c.1)
       ring } : (R × R) →+ ((R × R) →ₗ[ℤ] R)).toIntLinearMap

private abbrev detMod : VM ⊗ VM ⟶ M := ModuleCat.ofHom (TensorProduct.lift detModBilinear)

private theorem reduction_square : det ≫ red = (quotient ⊗ₘ quotient) ≫ detMod := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  change ((a.1 * b.2 - a.2 * b.1 : ℤ) : R) =
    (a.1 : R) * (b.2 : R) - (a.2 : R) * (b.1 : R)
  simp only [Int.cast_sub, Int.cast_mul]

private instance tensor_quotient_epi : Epi (quotient ⊗ₘ quotient) :=
  epi_tensorHom_of_preservesEpimorphisms (f := quotient) (g := quotient)

private theorem modular_signed_descent :
    (β_ VM VM).hom ≫ detMod = (-1 : ℤ) • (detMod ≫ 𝟙 M) := by
  exact pairing_signedSwap_of_epi (a := quotient) (b := quotient) (d₀ := red) (q := red)
    (f := det) (g := det) (f' := detMod) (g' := detMod) (c := 𝟙 Z) (c' := 𝟙 M)
    (-1) reduction_square reduction_square (by simp) det_swap

example : (β_ VM VM).hom ≫ detMod = (-1 : ℤ) • (detMod ≫ 𝟙 M) :=
  modular_signed_descent

example : ((β_ VM VM).hom ≫ detMod).hom
    (quotient.hom e₁ ⊗ₜ[ℤ] quotient.hom e₂) = (-1 : R) := by
  rw [modular_signed_descent, Category.comp_id]
  change (-1 : ℤ) • (1 : R) = (-1 : R)
  simp only [neg_one_zsmul]

example : Epi (quotient ⊗ₘ quotient) := inferInstance

example : quotient.hom ((6 : ℤ), 0) = 0 := by
  change ((6 : R), (0 : R)) = (0, 0)
  decide

example : ((6 : ℤ), 0) ≠ (0 : V) := by decide

example : ((β_ VM VM).hom ≫ detMod).hom
    (quotient.hom e₁ ⊗ₜ[ℤ] quotient.hom e₂) ≠
      detMod.hom (quotient.hom e₁ ⊗ₜ[ℤ] quotient.hom e₂) := by
  rw [modular_signed_descent, Category.comp_id]
  change (-1 : ℤ) • (1 : R) ≠ (1 : R)
  simp only [neg_one_zsmul]
  decide

private abbrev μ : Z ⊗ Z ⟶ Z := (λ_ Z).hom
private abbrev a : Z ⟶ Z := 2 • 𝟙 Z
private abbrev b : Z ⟶ Z := 3 • 𝟙 Z
private abbrev d : Z ⟶ Z := 5 • 𝟙 Z
private abbrev x : Z ⟶ Z := 6 • 𝟙 Z
private abbrev l : Z ⟶ Z := 30 • 𝟙 Z
private abbrev q : Z ⟶ Z := 30 • 𝟙 Z

private theorem first_square : μ ≫ x = (a ⊗ₘ b) ≫ μ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro r
  apply LinearMap.ext
  intro s
  change 6 * (r * s) = (2 * r) * (3 * s)
  ring

private theorem second_square : μ ≫ l = (x ⊗ₘ d) ≫ μ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro r
  apply LinearMap.ext
  intro s
  change 30 * (r * s) = (6 * r) * (5 * s)
  ring

example : (μ ⊗ₘ 𝟙 Z) ≫ μ ≫ 𝟙 Z ≫ q =
    ((a ⊗ₘ b) ⊗ₘ d) ≫ (μ ⊗ₘ 𝟙 Z) ≫ μ ≫ 𝟙 Z := by
  exact iteratedPair_left_comparison first_square second_square (by simp)

example : (((μ ⊗ₘ 𝟙 Z) ≫ μ ≫ 𝟙 Z ≫ q).hom
    (((1 : ℤ) ⊗ₜ[ℤ] 1) ⊗ₜ[ℤ] 1)) = (30 : ℤ) := by
  change 30 * ((1 : ℤ) * 1 * 1) = 30
  ring

end IntegralPairingDescentTests
