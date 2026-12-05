/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-! # Tests for prime-power divisibility of even-indexed Lucas terms -/

namespace MathlibExtTest.LucasPrimePowerDivisibility

open MetaMathlibExt

private abbrev params : LucasSequenceParams := ⟨6, 5, by decide⟩

-- The roots are 5 and 1. Binet gives U₄ = 156 and U₆ = 3906, so exactly U₄ is a multiple
-- of 4. Check the two corresponding index conditions independently as well.
example :
    ((2 : ℤ) ^ (1 + 1 : ℕ) ∣ lucasU params (2 * 2)) ∧ (2 : ℕ) ∣ 2 ∧
    ¬ ((2 : ℤ) ^ (1 + 1 : ℕ) ∣ lucasU params (2 * 3)) ∧ ¬ (2 : ℕ) ∣ 3 := by
  have hb := (lucas_binet_formulas_of_field params (5 : ℚ) 1
    (by norm_num [params]) (by norm_num [params])).1 (by decide)
  have h4 : lucasU params (2 * 2) = 156 := by
    exact_mod_cast (show (lucasU params (2 * 2) : ℚ) = 156 from by
      rw [(hb (2 * 2)).1]
      norm_num)
  have h6 : lucasU params (2 * 3) = 3906 := by
    exact_mod_cast (show (lucasU params (2 * 3) : ℚ) = 3906 from by
      rw [(hb (2 * 3)).1]
      norm_num)
  rw [h4, h6]
  decide

-- Client examples exercise sufficiency and rule out divisibility at the odd index multiplier.
example : (2 : ℤ) ^ (1 + 1 : ℕ) ∣ lucasU params (2 * 2) :=
  (prime_pow_succ_dvd_lucasU_two_mul_iff params (by decide) 2 1 Nat.prime_two
    (by decide) (by decide) (by decide) 2 (by decide)).mpr (by decide)

example : ¬ (2 : ℤ) ^ (1 + 1 : ℕ) ∣ lucasU params (2 * 3) := fun h =>
  (by decide : ¬ (2 : ℕ) ∣ 3)
    ((prime_pow_succ_dvd_lucasU_two_mul_iff params (by decide) 2 1 Nat.prime_two
      (by decide) (by decide) (by decide) 3 (by decide)).mp h)

end MathlibExtTest.LucasPrimePowerDivisibility
