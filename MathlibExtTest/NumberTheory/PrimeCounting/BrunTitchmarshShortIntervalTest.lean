/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval
import Mathlib.Tactic.NormNum

/-! Concrete clients for the pointwise short-interval bound. -/

-- The prime 11 is the excluded left endpoint and 19 is the included right endpoint.
private theorem right_endpoint_included :
    Nat.primeCountingMod 19 4 3 - Nat.primeCountingMod (19 - 8) 4 3 = 1 := by
  decide

-- Both endpoint counts are populated. Their difference counts seven primes.
private theorem populated_short_interval_count :
    Nat.primeCountingMod 59 4 3 - Nat.primeCountingMod (59 - 49) 4 3 = 7 := by
  decide

-- At the first admissible sieve level, apply the theorem to a nonempty interval and
-- simplify the count to the integer computed independently above.
private theorem first_sieve_level :
    ((Nat.totient 4 : ℝ) * Real.log (7 / 2) / 49) * 7 ≤
      Real.log (7 / 2) * (1 / Real.log 10 + (10 : ℝ) ^ 2 / (4 * (7 / 2) ^ 2)) := by
  have hu : (7 / 2 : ℝ) = Real.sqrt ((49 : ℝ) / (4 : ℕ)) := by
    rw [show ((49 : ℝ) / (4 : ℕ)) = (7 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (7 / 2 : ℝ))]
  have h := Nat.brun_titchmarsh_short_interval
    (X := 59) (Y := 49) (k := 4) (l := 3) (z := 10) (u := 7 / 2)
    (by decide) (by decide) (by decide) (by decide) hu (by norm_num)
  have hcount : Nat.primeCountingMod 59 4 3 - Nat.primeCountingMod (59 - 49) 4 3 = 7 := by
    decide
  rwa [hcount] at h

-- An even representative modulo an odd modulus needs an odd lift in the sieve.
private theorem odd_modulus :
    ((Nat.totient 3 : ℝ) * Real.log 2 / 12) * 2 ≤
      Real.log 2 * (1 / Real.log 11 + (11 : ℝ) ^ 2 / (4 * (2 : ℝ) ^ 2)) := by
  have hu : (2 : ℝ) = Real.sqrt ((12 : ℝ) / (3 : ℕ)) := by
    rw [show ((12 : ℝ) / (3 : ℕ)) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  have h := Nat.brun_titchmarsh_short_interval
    (X := 17) (Y := 12) (k := 3) (l := 2) (z := 11) (u := 2)
    (by decide) (by decide) (by decide) (by decide) hu (by norm_num)
  have hcount : Nat.primeCountingMod 17 3 2 - Nat.primeCountingMod (17 - 12) 3 2 = 2 := by
    decide
  rwa [hcount] at h

-- At Y = X and modulus one, the interval includes every prime up to X.
private theorem full_interval_modulus_one :
    (Real.log 4 / 16) * 6 ≤
      Real.log 4 * (1 / Real.log 10 + (10 : ℝ) ^ 2 / (4 * (4 : ℝ) ^ 2)) := by
  have hu : (4 : ℝ) = Real.sqrt ((16 : ℝ) / (1 : ℕ)) := by
    rw [show ((16 : ℝ) / (1 : ℕ)) = (4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (4 : ℝ))]
  have h := Nat.brun_titchmarsh_short_interval
    (X := 16) (Y := 16) (k := 1) (l := 0) (z := 10) (u := 4)
    (by decide) (by decide) (by decide) (by decide) hu (by norm_num)
  have hcount : Nat.primeCountingMod 16 1 0 - Nat.primeCountingMod (16 - 16) 1 0 = 6 := by
    decide
  simpa only [hcount, Nat.cast_ofNat, Nat.totient_one, Nat.cast_one, one_mul] using h

-- The caller can leave the level symbolic even for a fixed nonempty interval.
private theorem arbitrary_sieve_level (z : ℕ) (hz : 10 ≤ z) :
    ((Nat.totient 4 : ℝ) * Real.log (3 / 2) / 9) * 1 ≤
      Real.log (3 / 2) * (1 / Real.log z + (z : ℝ) ^ 2 / (4 * (3 / 2) ^ 2)) := by
  have hu : (3 / 2 : ℝ) = Real.sqrt ((9 : ℝ) / (4 : ℕ)) := by
    rw [show ((9 : ℝ) / (4 : ℕ)) = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (3 / 2 : ℝ))]
  have h := Nat.brun_titchmarsh_short_interval
    (X := 17) (Y := 9) (k := 4) (l := 3) (z := z) (u := 3 / 2)
    (by decide) (by decide) (by decide) hz hu (by norm_num)
  have hcount : Nat.primeCountingMod 17 4 3 - Nat.primeCountingMod (17 - 9) 4 3 = 1 := by
    decide
  simpa only [hcount, Nat.cast_ofNat, Nat.cast_one] using h

-- The explicit right-hand side vanishes at z = 0, although the normalized
-- count can be strictly positive. Some restriction on the sieve level is necessary.
private theorem zero_sieve_level_fails :
    ¬ (((Nat.totient 4 : ℝ) * Real.log (7 / 2) / 49) * 7 ≤
      Real.log (7 / 2) * (1 / Real.log 0 + (0 : ℝ) ^ 2 / (4 * (7 / 2) ^ 2))) := by
  have hlog : 0 < Real.log (7 / 2 : ℝ) := Real.log_pos (by norm_num)
  have htot : 0 < (Nat.totient 4 : ℝ) := by positivity
  have hpos : 0 < ((Nat.totient 4 : ℝ) * Real.log (7 / 2) / 49) * 7 := by positivity
  simpa using not_le.mpr hpos

-- Below the logarithm threshold the right-hand side can be strictly negative,
-- even with the prescribed square root, whereas the interval contains no primes.
private theorem below_logarithm_threshold_fails :
    ¬ (((Nat.totient 4 : ℝ) * Real.log (1 / 2) / 1) *
      ((Nat.primeCountingMod 1 4 3 - Nat.primeCountingMod (1 - 1) 4 3 : ℕ) : ℝ) ≤
        Real.log (1 / 2) * (1 / Real.log 10 + (10 : ℝ) ^ 2 / (4 * (1 / 2) ^ 2))) := by
  have _hu : (1 / 2 : ℝ) = Real.sqrt ((1 : ℝ) / (4 : ℕ)) := by
    rw [show ((1 : ℝ) / (4 : ℕ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hcount : Nat.primeCountingMod 1 4 3 - Nat.primeCountingMod (1 - 1) 4 3 = 0 := by
    decide
  have hlogz : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogu : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  rw [hcount, Nat.cast_zero, mul_zero]
  exact not_le.mpr (mul_neg_of_neg_of_pos hlogu (by positivity))
