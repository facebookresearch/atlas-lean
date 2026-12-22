/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.ParallelWordAssembly
import Mathlib.Tactic.NormNum

/-! # Regression checks for the parallel word-assembly model

Two letters over a two-letter alphabet with target word `(0, 1)`. In the first guess array,
position `0` shows its letter `0` in every round, and position `1` shows `0` in rounds `1` and `2`
and its letter `1` in round `3` (and `0` afterwards), so the word is complete after exactly `3`
rounds. In the second array, position `0` is wrong only in round `1` and position `1` is wrong
only in round `2`: parallel selection needs `2` rounds, since a correct letter is kept, while
blind search, which needs one round with both letters right, needs `3`. -/

namespace DomainsTest.Biology.PopulationGenetics.ParallelWordAssembly

open Domains.Biology.PopulationGenetics.ParallelWordAssembly MeasureTheory
open scoped Real

private def target : Fin 2 → Fin 2 := ![0, 1]

/-- Position `0` is always right; position `1` is first right in round `3` and wrong in rounds
`1` and `2`. -/
private def lateSecond : Fin 2 × ℕ → Fin 2 := fun p =>
  if p.1 = 0 then 0 else if p.2 = 2 then 1 else 0

/-- Position `0` is wrong only in round `1`, position `1` only in round `2`. -/
private def staggered : Fin 2 × ℕ → Fin 2 := fun p =>
  if p.1 = 0 then (if p.2 = 0 then 1 else 0) else (if p.2 = 1 then 0 else 1)

example : rounds target lateSecond = 3 := by
  refine rounds_eq_of_isLeast (r := 3) ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨0, by norm_num, by simp [lateSecond, target]⟩
    · exact ⟨2, by norm_num, by simp [lateSecond, target]⟩
  · intro r hr
    refine ⟨1, fun n hn => ?_⟩
    have : n < 2 := by omega
    interval_cases n <;> simp [lateSecond, target]

example : rounds target staggered = 2 := by
  refine rounds_eq_of_isLeast (r := 2) ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨1, by norm_num, by simp [staggered, target]⟩
    · exact ⟨0, by norm_num, by simp [staggered, target]⟩
  · intro r hr
    interval_cases r
    · exact ⟨0, fun n hn => by omega⟩
    · refine ⟨0, fun n hn => ?_⟩
      have : n = 0 := by omega
      subst this
      simp [staggered, target]

example : blindRounds target staggered = 3 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨2, by norm_num, fun i => ?_⟩
    fin_cases i <;> simp [staggered, target]
  · refine le_csInf ⟨3, 2, by norm_num, fun i => ?_⟩ fun r ⟨n, hn, hall⟩ => ?_
    · fin_cases i <;> simp [staggered, target]
    · by_contra h
      have hn2 : n < 2 := by omega
      have h0 := hall 0
      have h1 := hall 1
      interval_cases n <;> simp [staggered, target] at h0 h1

/-- The parallel count never exceeds the blind count: `2 ≤ 3`. -/
example : rounds target staggered ≤ blindRounds target staggered :=
  rounds_le_blindRounds ⟨2, fun i => by fin_cases i <;> simp [staggered, target]⟩

/-- With no letters to guess no round is needed. -/
example (g : Fin 0 × ℕ → Fin 2) : rounds (fun i => i.elim0) g = 0 := rounds_zero _ _

/-- The guess law is a probability measure for the example alphabets and word lengths,
including the source's `K = 40` letters and `L = 20000` positions. -/
example : IsProbabilityMeasure (guessLaw 40 20000) := isProbabilityMeasure_guessLaw (by norm_num)

example : IsProbabilityMeasure (guessLaw 2 2) := isProbabilityMeasure_guessLaw (by norm_num)

/-- The letter law is a probability measure for a nonempty alphabet, and the identity
`Γ(-1 - χ) (1 + χ) = -Γ(-χ)` rewrites the oscillating term into its classical form. -/
example : IsProbabilityMeasure (letterLaw 2) := isProbabilityMeasure_letterLaw (by norm_num)

example (u : ℝ) (k : ℕ) : oscillationTerm (growthBase 2) u k =
    -(Complex.Gamma (-(2 * π * Complex.I * ((k : ℂ) + 1) / Real.log (growthBase 2))) *
      Complex.exp (2 * π * Complex.I * ((k : ℂ) + 1) * u)).re := by
  refine oscillationTerm_eq_neg_gamma ?_ u k
  have : growthBase 2 = 2 := by norm_num [growthBase]
  rw [this]
  exact (Real.log_pos (by norm_num)).ne'

/-- The alphabet ratio `X = K / (K - 1)` is `2` for two letters and `40 / 39` for forty. -/
example : growthBase 2 = 2 := by norm_num [growthBase]

example : growthBase 40 = 40 / 39 := by norm_num [growthBase]

/-- `β` is `1`-periodic in `log_X L`, so doubling the word length over a two-letter alphabet
(`X = 2`) does not change `β`. -/
example : beta (growthBase 2) (2 * 5) = beta (growthBase 2) 5 := by
  have hX : growthBase 2 = 2 := by norm_num [growthBase]
  rw [← hX]
  exact beta_mul_growthBase (by rw [hX]; norm_num) (by norm_num)

end DomainsTest.Biology.PopulationGenetics.ParallelWordAssembly
