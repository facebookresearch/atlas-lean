/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.NumberField.Ideal.NormDividingInteger

/-! # Tests of the norm bound for an ideal dividing an integer -/

open scoped NumberField

namespace NumberField.NormDividingIntegerTest

/-- The ideal `2ℤ` of `𝓞 ℚ` has absolute norm `2`. -/
private theorem absNorm_span_two : Ideal.absNorm (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}) = 2 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- `4ℤ ⊆ 2ℤ` in `𝓞 ℚ`. -/
private theorem span_four_le_span_two :
    Ideal.span {((4 : ℕ) : 𝓞 ℚ)} ≤ Ideal.span {((2 : ℕ) : 𝓞 ℚ)} :=
  Ideal.span_singleton_le_span_singleton.2 ⟨2, by push_cast; norm_num⟩

/-- Non-vacuity: for every number field `K` and every `d ≥ 1`, the ideal `D = d𝓞 K` satisfies
the hypotheses, and item 1 gives `N(d𝓞 K) ∣ d ^ [K : ℚ]`. -/
example {K : Type*} [Field K] [NumberField K] {d : ℕ} (hd : 1 ≤ d) :
    Ideal.absNorm (Ideal.span {(d : 𝓞 K)}) ∣ d ^ Module.finrank ℚ K :=
  (absNorm_dvd_pow_of_span_natCast_le hd le_rfl).1.1

/-- Item 2 for `K = ℚ`, `d = 4 = 2 ^ 2` and `D = 2ℤ`: `N(D) = 2 = 2 ^ 1`, so `h = 1` and
`m = 2 h - n k = 0`, and `-(1 / 2) log 4 + log 2 = 0`. -/
example : -((Module.finrank ℚ ℚ : ℝ) / 2) * Real.log (4 : ℕ) +
    Real.log (Ideal.absNorm (Ideal.span {((2 : ℕ) : 𝓞 ℚ)})) = 0 := by
  obtain ⟨h, hN, -, hlog, -⟩ :=
    (absNorm_dvd_pow_of_span_natCast_le (by norm_num) span_four_le_span_two).2 2 2
      Nat.prime_two (by norm_num)
  rw [absNorm_span_two] at hN
  have h1 : h = 1 := Nat.pow_right_injective le_rfl (by simpa using hN.symm)
  subst h1
  rw [hlog, Module.finrank_self]
  norm_num

/-- Item 2 with `k = 0`: for `d = 1 = p ^ 0`, the only ideal containing `1` is `𝓞 K`, of norm
`p ^ 0 = 1`. -/
example {K : Type*} [Field K] [NumberField K] :
    ∃ h ≤ 0, Ideal.absNorm (⊤ : Ideal (𝓞 K)) = 3 ^ h := by
  obtain ⟨h, hN, hh, -⟩ :=
    (absNorm_dvd_pow_of_span_natCast_le (K := K) le_rfl le_top).2 3 0 Nat.prime_three rfl
  exact ⟨h, by simpa using hh, hN⟩

/-- The hypothesis `d ≥ 1` is needed for the upper bound on `log N(D)`: for `d = 0`, every ideal
contains `d`, and `D = 2ℤ` in `𝓞 ℚ` has `log N(D) = log 2 > 0 = [ℚ : ℚ] log 0`. -/
example : ¬ Real.log (Ideal.absNorm (Ideal.span {((2 : ℕ) : 𝓞 ℚ)})) ≤
    Module.finrank ℚ ℚ * Real.log (0 : ℕ) := by
  rw [absNorm_span_two]
  norm_num [Real.log_pos]

end NumberField.NormDividingIntegerTest
