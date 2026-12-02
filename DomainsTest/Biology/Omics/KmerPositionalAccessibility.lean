/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.KmerPositionalAccessibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for the positional Poisson model.

For `K = M = 1` the columns have offsets `0` and `1`. The observed bases are `0`, `1`, and `2`.
The word `0` starts at `-1`, `1`, and `2`. In column `1` these starts affect bases `0`, `2`,
and `3`, of which only `0` and `2` are observed.
-/

open Domains.Biology.Omics.KmerPositionalAccessibility
open scoped BigOperators

namespace DomainsTest.Biology.Omics.KmerPositionalAccessibility

private def genome (i : ℤ) : Fin 4 := if i = -1 ∨ i = 1 ∨ i = 2 then 0 else 1

private def observed : Finset ℤ := {0, 1, 2}

private def counts (i : ℤ) : ℕ := if i = 0 then 3 else if i = 1 then 2 else 4

private def s : Fin 1 → Fin 4 := fun _ => 0

private def direction : Parameters 1 1 := (Pi.single (⟨0, s⟩, 1) 1, 0)

private def unitRates : Parameters 1 1 := 0

private theorem rate_zero (i : ℤ) : rate genome unitRates i = 1 := by
  simp [rate, unitRates]

/-- The columns of the source's two-base window are `0` and `1`, not `-1` and `0`. -/
example : offset (M := 1) 0 = 0 ∧ offset (M := 1) 1 = 1 := by decide

/-- With a unit effect in column `1`, the log-rate at base `0` is `1` and at base `1` is `0`. -/
example : rate genome direction 0 = Real.exp 1 ∧ rate genome direction 1 = 1 := by
  have h (i : ℤ) : logRate genome i direction = if wordAt genome 1 (i - 1) = s then 1 else 0 := by
    change (∑ k : Fin 1, ∑ d : Fin (2 * 1),
      direction.1 (⟨k, wordAt genome (k.val + 1) (i - offset d)⟩, d)) - 0 = _
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    have hne : (0 : Fin (2 * 1)) ≠ 1 := by decide
    have hd : offset (M := 1) 1 = 1 := by decide
    simp [direction, Pi.single_apply, hne, hd]
  have h0 : wordAt genome 1 (-1) = s := by decide
  have h1 : wordAt genome 1 0 ≠ s := by decide
  simp [rate, h, h0, h1]

example : Real.log (rate genome unitRates 0) = logRate genome 0 unitRates :=
  log_rate genome unitRates 0

private theorem affected : (observed.filter fun i => wordAt genome 1 (i - offset (M := 1) 1) = s)
    = {0, 2} := by decide

/-- The derivative in column `1` is `(3 - 1) + (4 - 1)`, from the two observed matches. -/
example : HasDerivAt
    (fun t : ℝ => logLikelihood genome observed counts (unitRates + t • direction)) 5 0 := by
  have h := hasDerivAt_logLikelihood_effect (genome := genome) (observed := observed)
    (counts := counts) unitRates 0 s 1
  change HasDerivAt
    (fun t : ℝ => logLikelihood genome observed counts (unitRates + t • direction))
    (∑ i ∈ observed with wordAt genome 1 (i - offset (M := 1) 1) = s,
      ((counts i : ℝ) - rate genome unitRates i)) 0 at h
  rw [affected] at h
  norm_num [Finset.sum_insert, counts, rate_zero] at h
  exact h

/-- The derivative in the global offset is `-((3 - 1) + (2 - 1) + (4 - 1))`. -/
example : HasDerivAt
    (fun t : ℝ => logLikelihood genome observed counts (unitRates + t • (0, 1))) (-6) 0 := by
  have h := hasDerivAt_logLikelihood_offset (genome := genome) (observed := observed)
    (counts := counts) unitRates
  norm_num [observed, Finset.sum_insert, counts, rate_zero] at h ⊢
  exact h

/-- A positive penalty weight is allowed. -/
example : ConcaveOn ℝ Set.univ
    (penalizedLogLikelihood (K := 1) (M := 1) genome observed counts 1) :=
  concaveOn_penalizedLogLikelihood (by norm_num)

private theorem localMax_unitCounts :
    IsLocalMax (penalizedLogLikelihood genome observed (fun _ => 1) 1) unitRates := by
  apply IsMaxOn.isLocalMax (s := Set.univ) _ Filter.univ_mem
  rw [isMaxOn_univ_iff]
  intro p
  have hlik : logLikelihood genome observed (fun _ => 1) p ≤
      logLikelihood genome observed (fun _ => 1) unitRates := by
    unfold logLikelihood
    apply Finset.sum_le_sum
    intro i _
    have h := Real.add_one_le_exp (logRate genome i p)
    rw [rate_zero]
    simp only [Nat.cast_one, one_mul, unitRates, map_zero, rate] at *
    linarith
  have hpen : 0 ≤ ∑ c : Coordinate 1 1, |p.1 c| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  simpa [penalizedLogLikelihood, unitRates] using
    (sub_le_self _ hpen).trans hlik

/-- A positive penalty and positive observed counts give a global maximizer for these data. -/
example : ∃ p : Parameters 1 1,
    IsMaxOn (penalizedLogLikelihood genome observed counts 1) Set.univ p :=
  exists_isMaxOn_penalizedLogLikelihood (by norm_num) ⟨0, by decide, by decide⟩

/-- Unit counts and zero parameters give a concrete local maximizer with positive penalty. -/
example : IsMaxOn (penalizedLogLikelihood genome observed (fun _ => 1) 1) Set.univ unitRates :=
  isMaxOn_of_isLocalMax (by norm_num) localMax_unitCounts

/-- With no effect columns, a positive global offset lowers the rate. -/
example : rate genome ((0, 1) : Parameters 1 0) 0 = Real.exp (-1) := by
  simp [rate, logRate]

private def genomeTwo (i : ℤ) : Fin 4 :=
  if i = -2 ∨ i = 1 then 0 else if i = -1 ∨ i = 2 then 1 else 2

private def word01 : Fin 2 → Fin 4 := fun a => if a = 0 then 0 else 1

private def word10 : Fin 2 → Fin 4 := fun a => if a = 0 then 1 else 0

private theorem twoBaseEffect (s : Fin 2 → Fin 4) (d : Fin (2 * 2)) :
    logRate (K := 2) (M := 2) genomeTwo 0 (Pi.single (⟨1, s⟩, d) 1, 0) =
      if wordAt genomeTwo 2 (-offset d) = s then 1 else 0 := by
  let p : Coordinate 2 2 → ℝ := Pi.single (⟨1, s⟩, d) 1
  change (∑ k : Fin 2, ∑ e : Fin (2 * 2),
    p (⟨k, wordAt genomeTwo (k.val + 1) (0 - offset e)⟩, e)) - 0 = _
  rw [sub_zero, Finset.sum_eq_single (1 : Fin 2)]
  · rw [Finset.sum_eq_single d]
    · simp [p, Pi.single_apply]
    · intro e _ he
      simp [p, he]
    · simp
  · intro k _ hk
    simp [p, hk]
  · simp

/-- The word `01` starts at `1` and `-2`, so both window endpoints affect base `0`. The reversed
word `10` does not match at the far positive offset. -/
example : offset (M := 2) 0 = -1 ∧ offset (M := 2) 3 = 2 ∧
    logRate (K := 2) (M := 2) genomeTwo 0 (Pi.single (⟨1, word01⟩, 0) 1, 0) = 1 ∧
    logRate (K := 2) (M := 2) genomeTwo 0 (Pi.single (⟨1, word01⟩, 3) 1, 0) = 1 ∧
    logRate (K := 2) (M := 2) genomeTwo 0 (Pi.single (⟨1, word10⟩, 3) 1, 0) = 0 := by
  have hLeft : wordAt genomeTwo 2 (-offset (M := 2) 0) = word01 := by decide
  have hRight : wordAt genomeTwo 2 (-offset (M := 2) 3) = word01 := by decide
  have hOrder : wordAt genomeTwo 2 (-offset (M := 2) 3) ≠ word10 := by decide
  exact ⟨by decide, by decide, by rw [twoBaseEffect, ite_eq_left hLeft],
    by rw [twoBaseEffect, ite_eq_left hRight], by rw [twoBaseEffect, ite_eq_right hOrder]⟩

end DomainsTest.Biology.Omics.KmerPositionalAccessibility
