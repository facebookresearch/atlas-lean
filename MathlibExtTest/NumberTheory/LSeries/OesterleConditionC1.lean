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

/-- The bound for `G`, for a fundamental discriminant and characters bounded by `1`. -/
example {D : ℤ} (hD : MetaMathlibExt.IsFundamentalDiscriminant D) (γ η : ℕ →*₀ ℂ)
    (hγ : ∀ p, p.Prime → ‖γ p‖ ≤ 1) (hη : ∀ p, p.Prime → ‖η p‖ ≤ 1) (n : ℕ) :
    ‖(MetaMathlibExt.twistedFactorCoeff D γ ⍟ MetaMathlibExt.twistedFactorCoeff D η) n‖ ≤
      (MetaMathlibExt.dedekindZetaQuotientCoeff D ⍟ MetaMathlibExt.dedekindZetaQuotientCoeff D) n :=
  MetaMathlibExt.norm_coeff_le_dedekindZeta_div_zeta_sq hD γ η hγ hη n

end MathlibExtTest.NumberTheory.LSeries.OesterleConditionC1
