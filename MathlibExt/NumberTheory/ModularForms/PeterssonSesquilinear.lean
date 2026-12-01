/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PeterssonProperties

/-!
# The Petersson pairing is a Hermitian sesquilinear form

`CuspForm.petersson` is conjugate-linear in its first argument, linear in its second, and
conjugate-symmetric (`CuspForm.petersson_sesquilinear`).
-/

@[expose] public section

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- The Petersson pairing is additive in its second argument.
lemma petersson_add_right [NeZero N] (f g₁ g₂ : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    petersson f (g₁ + g₂) = petersson f g₁ + petersson f g₂ := by
  rw [petersson_eq_integral, petersson_eq_integral, petersson_eq_integral,
    ← integral_add (petersson_eq_integral_gammaFundamentalSet f g₁).1
      (petersson_eq_integral_gammaFundamentalSet f g₂).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [UpperHalfPlane.petersson, FunLike.coe_add, Pi.add_apply]
  ring

-- The Petersson pairing is linear in its second argument.
lemma petersson_smul_right [NeZero N] (c : ℂ) (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    petersson f (c • g) = c * petersson f g := by
  rw [petersson_eq_integral, petersson_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [UpperHalfPlane.petersson, smul_apply, smul_eq_mul]
  ring

-- The Petersson pairing is conjugate-linear in its first argument.
lemma petersson_smul_left [NeZero N] (c : ℂ) (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    petersson (c • f) g = starRingEnd ℂ c * petersson f g := by
  rw [petersson_eq_integral, petersson_eq_integral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  simp only [UpperHalfPlane.petersson, smul_apply, smul_eq_mul, map_mul]
  ring

-- The Petersson pairing is conjugate-symmetric.
lemma petersson_conj_symm [NeZero N] (f g : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    petersson g f = starRingEnd ℂ (petersson f g) := by
  rw [petersson_eq_integral, petersson_eq_integral, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  exact UpperHalfPlane.petersson_symm k f g τ

/-- **The Petersson pairing is a Hermitian sesquilinear form.** For cusp forms of weight `k` on
`Γ₀(N)`, `N ≥ 1`, and `c ∈ ℂ`, the Petersson pairing `⟨f, g⟩` (`CuspForm.petersson`) satisfies
`⟨f₁ + f₂, g⟩ = ⟨f₁, g⟩ + ⟨f₂, g⟩`, `⟨c f, g⟩ = c̄ ⟨f, g⟩`, `⟨f, g₁ + g₂⟩ = ⟨f, g₁⟩ + ⟨f, g₂⟩`,
`⟨f, c g⟩ = c ⟨f, g⟩` and `⟨g, f⟩ = conj ⟨f, g⟩`.

Each identity is the integral over the fundamental set of the corresponding pointwise identity of
`conj f · g · yᵏ` (`petersson_eq_integral_gammaFundamentalSet`); conjugate symmetry integrates
`UpperHalfPlane.petersson_symm`.

Source: worked out here from the definitions. -/
theorem petersson_sesquilinear [NeZero N]
    (f f₁ f₂ g g₁ g₂ : CuspForm (CongruenceSubgroup.Gamma0 N) k) (c : ℂ) :
    petersson (f₁ + f₂) g = petersson f₁ g + petersson f₂ g ∧
    petersson (c • f) g = starRingEnd ℂ c * petersson f g ∧
    petersson f (g₁ + g₂) = petersson f g₁ + petersson f g₂ ∧
    petersson f (c • g) = c * petersson f g ∧
    petersson g f = starRingEnd ℂ (petersson f g) :=
  ⟨petersson_add_left f₁ f₂ g, petersson_smul_left c f g, petersson_add_right f g₁ g₂,
    petersson_smul_right c f g, petersson_conj_symm f g⟩

end CuspForm
