/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.RainbowCycleNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for the rainbow cycle number

* `R(1) = 1`: two parts of one vertex each force a rainbow cycle of length two, and the theorem's
  lower bound gives `R(1) ≥ 1`.
* `R(2) = 2`: the theorem gives `R(2) ≥ 2`, and `k (1 - 1/2) ^ (k - 1) < 1` for every `k ≥ 3`, so
  no admissible digraph has three or more parts of at most two vertices each.
* Seven parts of at most two vertices each are not admissible, as `7 (1 - 1/2) ^ 6 = 7/64 < 1`.
* The asymptotic bound with `ε = 1`: `R(d) ≤ 2 d log d` for large `d`.
-/

open MetaMathlibExt

namespace MathlibExtTest.GameTheory.FairDivision.RainbowCycleNumber

-- With at most one vertex per part, two parts give a rainbow cycle of length two.
private theorem not_admissiblePartCount_one_two :
    ¬ RainbowCycleNumber.AdmissiblePartCount 1 2 := by
  rintro ⟨n, G, part, hsurj, hcard, -, hin, hno⟩
  obtain ⟨a, ha⟩ := hsurj 0
  obtain ⟨b, hb⟩ := hsurj 1
  -- the incoming neighbour of `a` in part `1` is `b`, the only vertex there, and conversely
  have honly : ∀ i (u v : Fin n), part u = i → part v = i → u = v := fun i u v hu hv => by
    have h := hcard i
    by_contra hne
    have : 2 ≤ (Finset.univ.filter fun w => part w = i).card := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ.filter fun w => part w = i := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp [hu, hv]
      calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu, hua⟩ := hin a 1 (by rw [ha]; decide)
  obtain ⟨w, hw, hwb⟩ := hin b 0 (by rw [hb]; decide)
  rw [honly 1 u b hu hb] at hua
  rw [honly 0 w a hw ha] at hwb
  refine hno ⟨1, ![a, b], fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · exact hwb
    · exact hua

-- `R(1) = 1`.
example : (rainbowCycleNumber 1 le_rfl).1 = 1 := by
  have h1 := (rainbowCycleNumber_bounds.1 1 le_rfl).1
  have h2 := (rainbowCycleNumber_bounds.1 1 le_rfl).2
  have hadm : RainbowCycleNumber.AdmissiblePartCount 1 (rainbowCycleNumber 1 le_rfl).1 :=
    (rainbowCycleNumber 1 le_rfl).2.1
  have hne : (rainbowCycleNumber 1 le_rfl).1 ≠ 2 := fun h =>
    not_admissiblePartCount_one_two (h ▸ hadm)
  norm_num at h2
  omega

-- `2 ≤ R(2) ≤ 18`.
example : 2 ≤ (rainbowCycleNumber 2 (by norm_num)).1 ∧
    (rainbowCycleNumber 2 (by norm_num)).1 ≤ 18 :=
  rainbowCycleNumber_bounds.1 2 (by norm_num)

-- `k (1 - 1/2) ^ (k - 1) < 1` for every `k ≥ 3`.
private theorem mul_half_pow_lt_one (k : ℕ) (hk : 3 ≤ k) :
    (k : ℝ) * (1 - 1 / (2 : ℝ)) ^ (k - 1) < 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : (1 - 1 / (2 : ℝ)) ^ (k + 1 - 1) = (1 - 1 / (2 : ℝ)) ^ (k - 1) * (1 / 2) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      norm_num
    rw [hpow]
    have h0 : (0 : ℝ) ≤ (1 - 1 / (2 : ℝ)) ^ (k - 1) := by positivity
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    nlinarith

-- `R(2) = 2`.
example : (rainbowCycleNumber 2 (by norm_num)).1 = 2 := by
  have hlow := (rainbowCycleNumber_bounds.1 2 (by norm_num)).1
  have hadm := (rainbowCycleNumber 2 (by norm_num)).2.1
  by_contra hne
  have hr3 : 3 ≤ (rainbowCycleNumber 2 (by norm_num)).1 := by omega
  have key := RainbowCycleNumber.one_le_mul_pow_of_admissiblePartCount hadm (by omega)
  have := mul_half_pow_lt_one _ hr3
  push_cast at key this
  linarith

-- Seven parts of at most two vertices each are not admissible: `7 (1 - 1/2) ^ 6 = 7/64 < 1`.
example : ¬ RainbowCycleNumber.AdmissiblePartCount 2 7 := fun h => by
  have := RainbowCycleNumber.one_le_mul_pow_of_admissiblePartCount h (by norm_num)
  norm_num at this

-- `R(d) ≤ 2 d log d` for large `d`.
example : ∃ D : ℕ, ∀ d (hd : 1 ≤ d), D ≤ d →
    ((rainbowCycleNumber d hd).1 : ℝ) ≤ 2 * d * Real.log d := by
  obtain ⟨D, hD⟩ := rainbowCycleNumber_bounds.2.2 1 one_pos
  exact ⟨D, fun d hd hdD => by simpa [one_add_one_eq_two] using hD d hd hdD⟩

end MathlibExtTest.GameTheory.FairDivision.RainbowCycleNumber
