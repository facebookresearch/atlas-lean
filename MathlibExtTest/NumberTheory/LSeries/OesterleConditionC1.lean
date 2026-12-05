/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.LSeries.OesterleConditionC1

/-!
# Tests for Goldfeld's condition (C1) for the series of a weight-two newform
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.LSeries.OesterleConditionC1

open scoped LSeries.notation

/-- With `α = β = 1`, the series `Ψ` is `ζ(2s - 1)²` itself, and the bound holds. -/
example (n : ℕ) :
    ‖(MetaMathlibExt.sqCoeff ⇑(1 : ℕ →*₀ ℂ) ⍟ MetaMathlibExt.sqCoeff ⇑(1 : ℕ →*₀ ℂ)) n‖ ≤
      (MetaMathlibExt.sqWeight ⍟ MetaMathlibExt.sqWeight) n :=
  MetaMathlibExt.norm_coeff_le_zeta_two_mul_sub_one_sq_of_isSatakePair (α := 1) (β := 1)
    (fun p _ => by simp [MathlibExt.NumberTheory.RamanujanExponent.IsSatakePair]) 1 1
    (fun p hp => by simp [MonoidWithZeroHom.one_apply_of_ne_zero hp.ne_zero])
    (fun p hp => by simp [MonoidWithZeroHom.one_apply_of_ne_zero hp.ne_zero]) n

/-- The prime-indexed form: with `c = c' = 1`, `‖c p‖ ≤ 1` holds at every prime. -/
example (n : ℕ) :
    ‖(MetaMathlibExt.sqCoeff ⇑(1 : ℕ →*₀ ℂ) ⍟ MetaMathlibExt.sqCoeff ⇑(1 : ℕ →*₀ ℂ)) n‖ ≤
      (MetaMathlibExt.sqWeight ⍟ MetaMathlibExt.sqWeight) n :=
  MetaMathlibExt.norm_coeff_le_zeta_two_mul_sub_one_sq 1 1
    (fun p hp => by simp [MonoidWithZeroHom.one_apply_of_ne_zero hp.ne_zero])
    (fun p hp => by simp [MonoidWithZeroHom.one_apply_of_ne_zero hp.ne_zero]) n

/-- The bound for `G`, for a fundamental discriminant and characters bounded by `1`. -/
example {D : ℤ} (hD : MetaMathlibExt.IsFundamentalDiscriminant D) (γ η : ℕ →*₀ ℂ)
    (hγ : ∀ p, p.Prime → ‖γ p‖ ≤ 1) (hη : ∀ p, p.Prime → ‖η p‖ ≤ 1) (n : ℕ) :
    ‖(MetaMathlibExt.twistedFactorCoeff D γ ⍟ MetaMathlibExt.twistedFactorCoeff D η) n‖ ≤
      (MetaMathlibExt.dedekindZetaQuotientCoeff D ⍟ MetaMathlibExt.dedekindZetaQuotientCoeff D) n :=
  MetaMathlibExt.norm_coeff_le_dedekindZeta_div_zeta_sq hD γ η hγ hη n

/-- `sqWeight` is `√n` on squares: its value at `4` is `2`. -/
example : MetaMathlibExt.sqWeight 4 = 2 := by
  have h : Nat.sqrt 4 = 2 := Nat.sqrt_eq' 2
  simp [MetaMathlibExt.sqWeight, show IsSquare 4 from ⟨2, rfl⟩, h]

/-- `sqWeight` vanishes off the squares. -/
example : MetaMathlibExt.sqWeight 2 = 0 := by
  simp [MetaMathlibExt.sqWeight, show ¬ IsSquare 2 by
    rintro ⟨r, hr⟩
    have : r ≤ 1 := by nlinarith
    interval_cases r <;> omega]

/-- `sqCoeff c` is `m c(m)` at `m²`: its value at `9` is `3 c(3)`. -/
example (c : ℕ → ℂ) : MetaMathlibExt.sqCoeff c 9 = 3 * c 3 := by
  have h : Nat.sqrt 9 = 3 := Nat.sqrt_eq' 3
  simp [MetaMathlibExt.sqCoeff, show IsSquare 9 from ⟨3, rfl⟩, h]

/-- `dedekindZetaQuotientCoeff D` takes the value `1` at `1`. -/
example (D : ℤ) : MetaMathlibExt.dedekindZetaQuotientCoeff D 1 = 1 := by
  simp [MetaMathlibExt.dedekindZetaQuotientCoeff, MetaMathlibExt.AbsMoebiusKronecker.nu_apply,
    MetaMathlibExt.kroneckerSym_one]

/-- `twistedFactorCoeff D γ` takes the value `1` at `1`. -/
example (D : ℤ) (γ : ℕ →*₀ ℂ) : MetaMathlibExt.twistedFactorCoeff D γ 1 = 1 := by
  simp [MetaMathlibExt.twistedFactorCoeff, LSeries.convolution_def,
    MetaMathlibExt.kroneckerSym_one]

end MathlibExtTest.NumberTheory.LSeries.OesterleConditionC1
