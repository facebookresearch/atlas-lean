/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruencesArtinHasseCoeffDenNotDvd

/-! # Tests for `MathlibExt.Algebra.DeepPowerSumCongruencesArtinHasseCoeffDenNotDvd` -/

namespace MathlibExtTest.Algebra.DeepPowerSumCongruencesArtinHasseCoeffDenNotDvd

open MetaMathlibExt PowerSeries

-- For p = 2, every coefficient denominator of the Artin–Hasse exponential is odd.
example (n : ℕ) : Odd (coeff n (subst
    (mk fun m : ℕ => if 2 ^ Nat.log 2 m = m then (m : ℚ)⁻¹ else 0)
    (exp ℚ) : PowerSeries ℚ)).den := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := artinHasse_coeff_den_not_dvd 2 n
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact h

-- For p = 3 and n = 2, the denominator is not divisible by 3.
example : ¬ 3 ∣ (coeff 2 (subst
    (mk fun m : ℕ => if 3 ^ Nat.log 3 m = m then (m : ℚ)⁻¹ else 0)
    (exp ℚ) : PowerSeries ℚ)).den := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact artinHasse_coeff_den_not_dvd 3 2

-- For p = 3, no coefficient denominator is 0 mod 3.
example (n : ℕ) : (coeff n (subst
    (mk fun m : ℕ => if 3 ^ Nat.log 3 m = m then (m : ℚ)⁻¹ else 0)
    (exp ℚ) : PowerSeries ℚ)).den % 3 ≠ 0 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := artinHasse_coeff_den_not_dvd 3 n
  intro hz
  exact h (Nat.dvd_of_mod_eq_zero hz)

-- The boundary case n = 0 for p = 2.
example : ¬ 2 ∣ (coeff 0 (subst
    (mk fun m : ℕ => if 2 ^ Nat.log 2 m = m then (m : ℚ)⁻¹ else 0)
    (exp ℚ) : PowerSeries ℚ)).den := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact artinHasse_coeff_den_not_dvd 2 0

end MathlibExtTest.Algebra.DeepPowerSumCongruencesArtinHasseCoeffDenNotDvd
