/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedDecreasingSubwords
import Mathlib.Tactic.LinearCombination

/-! # Equal counts with different continuations after a barred letter -/

namespace MetaMathlibExt.DecreasingSignedSubwordsTest

open PowerSeries

private abbrev B (v : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, !v⟩, ⟨.lt, true, true⟩, ⟨.lt, false, false⟩}

-- In the second class a positive bar rules out a later plain zero, even after a barred
-- zero intervenes. In the first class a second bar must repeat the first one's magnitude.
example :
    let a : Fin 4 → ℕ × Bool := ![(0, false), (1, true), (0, false), (1, true)]
    let b : Fin 4 → ℕ × Bool := ![(0, false), (1, true), (0, true), (0, true)]
    let c : Fin 4 → ℕ × Bool := ![(0, false), (1, true), (0, true), (0, false)]
    (∀ p ∈ B false, ¬ SignedInvSeqContains a p) ∧ SignedInvSeqContains a ⟨.gt, true, false⟩ ∧
      (∀ p ∈ B true, ¬ SignedInvSeqContains b p) ∧ SignedInvSeqContains b ⟨.gt, true, true⟩ ∧
      SignedInvSeqContains c ⟨.gt, true, false⟩ := by
  unfold SignedInvSeqContains; decide

example : signedInvAvoidCount (B false) 6 = 290 ∧ signedInvAvoidCount (B true) 6 = 290 := by
  let F := signedInvAvoidGF (B false)
  have h := signedInvSeq_wilf_and_gf_b1b0_b0b1_01.2
  change _ * F = _ at h
  have e : F - X * (7 • F - X * (18 • F - X * (21 • F - X * (11 • F - X * (2 • F))))) =
      1 - 5 * X + 10 * X ^ 2 - 10 * X ^ 3 + 3 * X ^ 4 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination h
  have c (n : ℕ) := congrArg (coeff n) e
  have h₀ := c 0; have h₁ := c 1; have h₂ := c 2; have h₃ := c 3
  have h₄ := c 4; have h₅ := c 5; have h₆ := c 6
  norm_num [map_sub, map_add, coeff_succ_X_mul, coeff_zero_X_mul, coeff_X_pow, coeff_X, coeff_one,
    map_nsmul, coeff_ofNat_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have left : signedInvAvoidCount (B false) 6 = 290 := by
    have : coeff 6 F = 290 := by linarith
    exact_mod_cast (coeff_signedInvAvoidGF (B false) 6).symm.trans this
  exact ⟨left, (congrFun signedInvSeq_wilf_and_gf_b1b0_b0b1_01.1 6).symm.trans left⟩

end MetaMathlibExt.DecreasingSignedSubwordsTest
