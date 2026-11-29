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
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Integral products and signed pairing descent

The alternating determinant on ℤ² has value1 on the ordered standard basis and−1 after
swapping it. The signed comparison laws are applied to that actual bilinear tensor map.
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
  simp only [Int.smul_eq_mul]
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

example : (β_ V V).hom ≫ det = (-1 : ℤ) • (det ≫ 𝟙 Z) := by
  apply pairing_signedSwap_of_mono_projection (𝟙 V) (𝟙 V) (𝟙 Z) (𝟙 Z)
    det det det det (𝟙 Z) (𝟙 Z) (-1)
  · simp
  · simp
  · simp
  · exact det_swap

example : (β_ V V).hom ≫ det = (-1 : ℤ) • (det ≫ 𝟙 Z) := by
  apply pairing_signedSwap_of_epi_projection (𝟙 V) (𝟙 V) (𝟙 Z) (𝟙 Z)
    det det det det (𝟙 Z) (𝟙 Z) (-1)
  · simp
  · simp
  · simp
  · exact det_swap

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
  exact iteratedPair_left_projection a b d x l q μ μ μ μ (𝟙 Z) (𝟙 Z)
    first_square second_square (by simp)

example : (((μ ⊗ₘ 𝟙 Z) ≫ μ ≫ 𝟙 Z ≫ q).hom
    (((1 : ℤ) ⊗ₜ[ℤ] 1) ⊗ₜ[ℤ] 1)) = (30 : ℤ) := by
  change 30 * ((1 : ℤ) * 1 * 1) = 30
  ring

end IntegralPairingDescentTests
