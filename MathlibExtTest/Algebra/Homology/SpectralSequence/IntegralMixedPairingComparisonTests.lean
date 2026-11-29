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

import MathlibExt.Algebra.Homology.SpectralSequencePairingCoherence
import MathlibExt.Algebra.Homology.SpectralSequencePairingAssociativityNaturality
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Integral mixed-product comparison controls

The actual alternating determinant gives ordered value1 and swapped value−1. Nontrivial
output comparison by multiplication by2 tests the signed comparison law, while the unit
product gives two genuinely equal associated triple products with value6. This scoped
client tests the general monoidal comparison infrastructure used by the page-coherence
proofs. It supplies no IntervalPairing or page-product outcome and does not claim to test
a complete multiplicative spectral sequence before the filtered-product producer exists.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace IntegralMixedPairingComparisonTests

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
  intro a b
  change det ((β_ V V).hom (a ⊗ₜ[ℤ] b)) = (-1 : ℤ) • det (a ⊗ₜ[ℤ] b)
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  change b.1 * a.2 - b.2 * a.1 = (-1 : ℤ) • (a.1 * b.2 - a.2 * b.1)
  simp only [Int.smul_eq_mul]
  ring

private abbrev two : Z ⟶ Z := 2 • 𝟙 Z
private abbrev projected : V ⊗ V ⟶ Z := det ≫ two

private theorem projected_swap : (β_ V V).hom ≫ projected = (-1 : ℤ) • projected := by
  have h := congrArg (fun f : V ⊗ V ⟶ Z => f ≫ two) det_swap
  simpa only [projected, Category.assoc, Category.comp_id,
    CategoryTheory.Preadditive.zsmul_comp] using h

example : projected.hom (e₁ ⊗ₜ[ℤ] e₂) = (2 : ℤ) := by
  change 2 * (1 * 1 - 0 * 0) = 2
  ring

example : ((β_ V V).hom ≫ projected).hom (e₁ ⊗ₜ[ℤ] e₂) = (-2 : ℤ) := by
  change two (det ((β_ V V).hom (e₁ ⊗ₜ[ℤ] e₂))) = -2
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  change 2 * (0 * 0 - 1 * 1) = (-2 : ℤ)
  ring

example : ((β_ V V).hom ≫ projected).hom (e₁ ⊗ₜ[ℤ] e₂) ≠
    projected.hom (e₁ ⊗ₜ[ℤ] e₂) := by
  change (-2 : ℤ) ≠ 2
  decide

example : (β_ V V).hom ≫ det ≫ two = (-1 : ℤ) • (det ≫ two) := by
  simpa only [projected, Category.assoc] using projected_swap

private abbrev μ : Z ⊗ Z ⟶ Z := (λ_ Z).hom
private abbrev leftProduct : (Z ⊗ Z) ⊗ Z ⟶ Z := (μ ⊗ₘ 𝟙 Z) ≫ μ
private abbrev rightProduct : (Z ⊗ Z) ⊗ Z ⟶ Z :=
  (α_ Z Z Z).hom ≫ (𝟙 Z ⊗ₘ μ) ≫ μ

private theorem associated : leftProduct = rightProduct := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro t z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      change (x * y) * z = x * (y * z)
      exact mul_assoc x y z
  | add x y hx hy => simpa only [map_add] using congrArg₂ HAdd.hAdd hx hy

example : leftProduct.hom (((1 : ℤ) ⊗ₜ[ℤ] 2) ⊗ₜ[ℤ] 3) = (6 : ℤ) := by
  change ((1 : ℤ) * 2) * 3 = 6
  ring

example : rightProduct.hom (((1 : ℤ) ⊗ₜ[ℤ] 2) ⊗ₜ[ℤ] 3) = (6 : ℤ) := by
  rw [← associated]
  change ((1 : ℤ) * 2) * 3 = 6
  ring

example : leftProduct = rightProduct := associated

end IntegralMixedPairingComparisonTests
