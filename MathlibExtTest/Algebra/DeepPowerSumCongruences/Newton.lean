/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.DeepPowerSumCongruences.Newton
import MathlibExt.Algebra.DeepPowerSumCongruences.PadicInt

/-! # Tests for deep power-sum congruences -/

open Polynomial MetaMathlibExt

-- For X² - 2 and X², the first power sums agree and the second differ by 4, not by 8.
example : let P := X ^ 2 - C (2 : ℤ); let Q := (X : ℤ[X]) ^ 2
    polyPowerSum P 1 = polyPowerSum Q 1 ∧ polyPowerSum P 2 - polyPowerSum Q 2 = 4 := by
  dsimp only
  have step (F : ℤ[X]) : polyPowerSum F 2 = -2 * polyElemSymm F 2 + (polyElemSymm F 1) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, polyPowerSum_succ, Fin.sum_univ_one]
    simp [polyPowerSum_one, pow_two]
  simp only [step, polyPowerSum_one, polyElemSymm, natDegree_X_pow_sub_C, natDegree_X_pow,
    coeff_sub, coeff_X_pow, coeff_C]
  norm_num

-- Modulo the prime ideal of the 2-adic integers, congruence of the first two signed
-- coefficients forces a multiple of four, not merely another multiple of two.
example {P Q : ℤ_[2][X]} (hP : P.Monic) (hQ : Q.Monic)
    (h₁ : polyElemSymm P 1 - polyElemSymm Q 1 ∈ Ideal.span {(2 : ℤ_[2])})
    (h₂ : polyElemSymm P 2 - polyElemSymm Q 2 ∈ Ideal.span {(2 : ℤ_[2])}) :
    ∃ t, polyPowerSum P 2 - polyPowerSum Q 2 = 4 * t := by
  have hA (n : ℕ) (hn : ¬ 2 ∣ n) : IsUnit (n : ℤ_[2]) := by
    exact PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.prime_two.coprime_iff_not_dvd.mpr hn))
  obtain ⟨c, hc, he⟩ := polyPowerSum_sub_mem_of_polyElemSymm_sub_mem hA
    (isDividedPowerIdeal_span_prime_padicInt 2) hP hQ (N := 2) (by decide) (by
      intro n hn hn₂
      interval_cases n <;> assumption)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  refine ⟨t, ?_⟩
  rw [he, Nat.cast_ofNat]
  ring
