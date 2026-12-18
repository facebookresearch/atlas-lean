/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Phases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Successive elimination phase tests

The main fixture has three arms with means `1`, `0` and `1/2`, observed exactly in every phase,
and radius `r t = 1 / t`. Arm `1` is removed in phase `1` and arm `2` in phase `3`:
`S 1 = {0, 1, 2}`, `S 2 = S 3 = {0, 2}` and `S 4 = {0}`. The first four phases draw
`3 + 3 + 2 + 2 = 10` samples, `4`, `2` and `4` of them from arms `0`, `1` and `2`, and no later
phase draws a sample. The cutoffs `c 1 = 4` and `c 2 = 8` satisfy `4 * r (c i) ≤ μ 0 - μ i`; the
theorems then give `1 ∉ S 4`, `2 ∉ S 8`, `S t = {0}` for `t ≥ 8`, per-arm counts at most `4` and
`8`, and total counts at most `4 + 8 + 8 = 20` and `2 * (4 + 8) = 24`, against the exact `10`.

A second fixture has two arms with exact estimates `1` and `0` and radius `1 / 4`; there the
bound `2 * ∑ i ∈ univ.erase best, c i = 2` is attained. Edge cases follow: a single arm, zero
radii (every arm is removed in the first phase, so `active_nonempty` needs positive radii) and two
arms of equal mean.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination.Phases

open Finset Cslib.MachineLearning.SuccessiveElimination

/-! ### Three arms observed exactly -/

/-- Means `1`, `0` and `1/2` of three arms. -/
private noncomputable abbrev μ3 : Fin 3 → ℝ := ![1, 0, 1 / 2]

/-- The estimates equal the means in every phase. -/
private noncomputable abbrev q3 : ℕ → Fin 3 → ℝ := fun _ => μ3

/-- The radius `r t = 1 / t`. -/
private noncomputable abbrev r3 : ℕ → ℝ := fun t => 1 / t

/-- Cutoffs `c 1 = 4` and `c 2 = 8`; `c 0` is not used. -/
private abbrev c3 : Fin 3 → ℕ := ![1, 4, 8]

private theorem best3 : ∀ j, μ3 j ≤ μ3 0 := by
  intro j
  fin_cases j <;> norm_num [μ3]

private theorem band3 : ∀ t, 0 < t → ∀ i, |q3 t i - μ3 i| < r3 t := by
  intro t ht i
  simp only [q3, r3, sub_self, abs_zero]
  exact one_div_pos.mpr (Nat.cast_pos.mpr ht)

private theorem cut3 : ∀ i, i ≠ 0 → 0 < c3 i ∧ 4 * r3 (c3 i) ≤ μ3 0 - μ3 i := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · norm_num [c3, r3, μ3]
  · norm_num [c3, r3, μ3]

private theorem univ3 : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide

/-- Every arm survives zero phases: `S 0` has three arms. -/
example : #(active q3 r3 0) = 3 := by
  rw [active_zero]
  decide

/-- Phase `0`: every arm survives, as the estimates differ by less than `2 * r 1 = 2`. -/
private theorem active3_one : active q3 r3 1 = univ := by
  ext i
  rw [show (1 : ℕ) = 0 + 1 from rfl, mem_active_succ, active_zero]
  refine ⟨fun h => h.1, fun _ => ⟨mem_univ _, fun j _ => ?_⟩⟩
  fin_cases i <;> fin_cases j <;> norm_num [q3, r3, μ3]

/-- Phase `1`: arm `1` is removed, as `1 - 0 ≥ 2 * r 2 = 1`, and the other arms survive. -/
private theorem active3_two : active q3 r3 2 = {0, 2} := by
  rw [active_succ 1, active3_one, univ3]
  ext i
  fin_cases i <;> norm_num [q3, r3, μ3]

/-- Phase `2`: arms `0` and `2` survive, as `1 - 1/2 < 2 * r 3 = 2/3`. -/
private theorem active3_three : active q3 r3 3 = {0, 2} := by
  rw [active_succ 2, active3_two]
  ext i
  fin_cases i <;> norm_num [q3, r3, μ3]

/-- Phase `3`: arm `2` is removed, as `1 - 1/2 ≥ 2 * r 4 = 1/2`. -/
private theorem active3_four : active q3 r3 4 = {0} := by
  rw [active_succ 3, active3_three]
  ext i
  fin_cases i <;> norm_num [q3, r3, μ3]

/-- After `1000` phases only arm `0` survives: `S 1000 ⊆ S 4 = {0}`, and `S 1000` is nonempty
since the radii are positive. -/
example : active q3 r3 1000 = {0} := by
  have hne := active_nonempty (q := q3) (r := r3)
    (fun t ht => one_div_pos.mpr (Nat.cast_pos.mpr ht)) 1000
  have hsub : active q3 r3 1000 ⊆ {0} := by
    rw [← active3_four]
    exact active_antitone (by norm_num)
  exact hne.subset_singleton_iff.1 hsub

/-- The arm `0` of largest mean survives every phase. -/
example : ∀ t, (0 : Fin 3) ∈ active q3 r3 t :=
  mem_active_of_forall_le best3 band3

/-- Arm `1` has gap `1 = 4 * r 4`, so it does not survive four phases. -/
example : (1 : Fin 3) ∉ active q3 r3 4 :=
  notMem_active_of_four_mul_le best3 band3 (by norm_num) (by norm_num [r3, μ3])

/-- Arm `2` has gap `1/2 = 4 * r 8`, so it does not survive eight phases. -/
example : (2 : Fin 3) ∉ active q3 r3 8 :=
  notMem_active_of_four_mul_le best3 band3 (by norm_num) (by norm_num [r3, μ3])

/-- The first four phases draw `3 + 3 + 2 + 2 = 10` samples. -/
private theorem samplesThrough3_four : samplesThrough q3 r3 4 = 10 := by
  have h0 : samplesThrough q3 r3 0 = 0 := by simp [samplesThrough]
  have cu : #(univ : Finset (Fin 3)) = 3 := by decide
  have c02 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
  rw [samplesThrough_succ 3, samplesThrough_succ 2, samplesThrough_succ 1, samplesThrough_succ 0,
    h0, active_zero, active3_one, active3_two, active3_three, cu, c02]
  decide

private theorem armSamplesThrough_add_one {k : ℕ} (q : ℕ → Fin k → ℝ) (r : ℕ → ℝ) (T : ℕ)
    (i : Fin k) : armSamplesThrough q r (T + 1) i = armSamplesThrough q r T i +
      if 1 < #(active q r T) ∧ i ∈ active q r T then 1 else 0 := by
  unfold armSamplesThrough
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- Of those samples, `4`, `2` and `4` come from arms `0`, `1` and `2`. -/
private theorem armSamples3_four : armSamplesThrough q3 r3 4 0 = 4 ∧
    armSamplesThrough q3 r3 4 1 = 2 ∧ armSamplesThrough q3 r3 4 2 = 4 := by
  have h0 : ∀ i, armSamplesThrough q3 r3 0 i = 0 := fun i => by simp [armSamplesThrough]
  have cu : #(univ : Finset (Fin 3)) = 3 := by decide
  have c02 : #({0, 2} : Finset (Fin 3)) = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [armSamplesThrough_add_one q3 r3 3, armSamplesThrough_add_one q3 r3 2,
      armSamplesThrough_add_one q3 r3 1, armSamplesThrough_add_one q3 r3 0, h0, active_zero,
      active3_one, active3_two, active3_three, cu, c02]
    decide

/-- The sample count is the sum of the per-arm counts: `10 = 4 + 2 + 4`. -/
example : samplesThrough q3 r3 4 = 4 + 2 + 4 := by
  rw [samplesThrough_eq_sum_armSamplesThrough, Fin.sum_univ_three, armSamples3_four.1,
    armSamples3_four.2.1, armSamples3_four.2.2]

/-- The sample count is monotone: the first three phases draw at most the `10` samples of the
first four. -/
example : samplesThrough q3 r3 3 ≤ 10 :=
  ((monotone_nat_of_le_succ (f := samplesThrough q3 r3)
    fun T => by rw [samplesThrough_succ]; omega) (by norm_num : 3 ≤ 4)).trans_eq
    samplesThrough3_four

/-- From phase `4` on a single arm survives, so the first `1000` phases also draw `10` samples. -/
example : samplesThrough q3 r3 1000 = 10 := by
  rw [samplesThrough_eq_of_card_le_one (q := q3) (r := r3) (c := 4)
    (by rw [active3_four]; simp) (by norm_num), samplesThrough3_four]

/-- With the cutoffs `4` and `8`, arm `1` is sampled at most `4` times (it is sampled twice) and
arm `2` at most `8` times (it is sampled four times), however many phases run. -/
example : armSamplesThrough q3 r3 1000 1 ≤ 4 ∧ armSamplesThrough q3 r3 1000 2 ≤ 8 :=
  ⟨armSamplesThrough_le_cutoff best3 band3 (by norm_num) (by norm_num [r3, μ3]) 1000,
    armSamplesThrough_le_cutoff best3 band3 (by norm_num) (by norm_num [r3, μ3]) 1000⟩

/-- With the cutoffs `4` and `8`, only arm `0` survives from phase `8 = max 4 8` on. -/
example : active q3 r3 8 = {0} :=
  active_eq_singleton best3 band3 c3 cut3 (by decide)

/-- With the cutoffs `4` and `8`, no sample is drawn after phase `8`. -/
example : samplesThrough q3 r3 1000 = samplesThrough q3 r3 8 := by
  have h := samplesThrough_eq_sup best3 band3 c3 cut3 (T := 1000) (by decide)
  rwa [show (univ.erase (0 : Fin 3)).sup c3 = 8 by decide] at h

/-- With the cutoffs `4` and `8`, at most `4 + 8 + 8 = 20` samples are drawn (`10` are). -/
example : samplesThrough q3 r3 1000 ≤ 20 := by
  have h := samplesThrough_le_sum_add_sup best3 band3 c3 cut3 1000
  rwa [show ∑ i ∈ univ.erase (0 : Fin 3), c3 i + (univ.erase (0 : Fin 3)).sup c3 = 20 by
    decide] at h

/-- With the cutoffs `4` and `8`, at most `2 * (4 + 8) = 24` samples are drawn (`10` are). -/
example : samplesThrough q3 r3 1000 ≤ 24 := by
  have h := samplesThrough_le_two_mul_sum best3 band3 c3 cut3 1000
  rwa [show 2 * ∑ i ∈ univ.erase (0 : Fin 3), c3 i = 24 by decide] at h

/-! ### Two arms observed exactly -/

/-- Two arms with exact estimates `1` and `0` and radius `1 / 4`: the second arm is removed in the
first phase. -/
theorem active_two_one : active (fun _ => ![(1 : ℝ), 0]) (fun _ => 1 / 4) 1 = {0} := by
  ext i
  fin_cases i <;> simp [mem_active_succ, Fin.forall_fin_two] <;> norm_num

/-- On the same two arms, the cutoff `1` of the second arm gives the same surviving set. -/
example : active (fun _ => ![(1 : ℝ), 0]) (fun _ => 1 / 4) 1 = {0} :=
  active_eq_singleton (μ := ![1, 0]) (best := 0) (fun j => by fin_cases j <;> norm_num)
    (fun t _ i => by fin_cases i <;> norm_num) (fun _ => 1)
    (fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · norm_num) (by decide)

/-- On the same two arms, the first five phases draw two samples, both in the first phase. -/
theorem samplesThrough_two_five :
    samplesThrough (fun _ => ![(1 : ℝ), 0]) (fun _ => 1 / 4) 5 = 2 := by
  rw [samplesThrough_eq_of_card_le_one (c := 1) (by rw [active_two_one]; simp) (by norm_num),
    samplesThrough_succ]
  simp [samplesThrough]

/-- On the same two arms, the bound `2 * ∑ i ∈ univ.erase best, c i` with the cutoff `1` is `2`,
which the two samples drawn attain. -/
example (T : ℕ) : samplesThrough (fun _ => ![(1 : ℝ), 0]) (fun _ => 1 / 4) T ≤ 2 := by
  have h := samplesThrough_le_two_mul_sum (q := fun _ => ![(1 : ℝ), 0]) (r := fun _ => 1 / 4)
    (μ := ![1, 0]) (best := 0) (fun j => by fin_cases j <;> norm_num)
    (fun t _ i => by fin_cases i <;> norm_num) (fun _ => 1)
    (fun i hi => by
      fin_cases i
      · exact absurd rfl hi
      · norm_num) T
  simpa using h

/-! ### Edge cases -/

/-- With one arm and positive radii, the arm survives every phase. -/
example (q : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ) (hr : ∀ t, 0 < t → 0 < r t) (t : ℕ) :
    active q r t = univ := by
  obtain ⟨i, hi⟩ := active_nonempty (q := q) hr t
  ext j
  rw [Subsingleton.elim j i]
  exact ⟨fun _ => mem_univ _, fun _ => hi⟩

/-- With one arm, no phase draws a sample. -/
example (q : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ) (T : ℕ) : samplesThrough q r T = 0 := by
  have h : #(active q r 0) ≤ 1 := by simp
  rw [samplesThrough_eq_of_card_le_one h (Nat.zero_le T)]
  simp [samplesThrough]

/-- With one arm, the cutoff statement holds from phase `0` on, as the largest cutoff over the
empty set of other arms is `0`. -/
example (q : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ) (μ : Fin 1 → ℝ)
    (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t) (t : ℕ) : active q r t = {0} :=
  active_eq_singleton (best := 0) (fun j => by rw [Subsingleton.elim j 0]) hband (fun _ => 1)
    (fun i hi => absurd (Subsingleton.elim i 0) hi) (by simp)

/-- With zero radii, every arm is removed in the first phase, since an arm is compared with
itself. -/
example {k : ℕ} (q : ℕ → Fin k → ℝ) : active q (fun _ => 0) 1 = ∅ := by
  ext i
  simp only [mem_active_succ, active_zero, mem_univ, true_and, notMem_empty, iff_false,
    not_forall]
  exact ⟨i, by simp⟩

/-- Two arms of equal mean both survive every phase under the bands. -/
example (q : ℕ → Fin 2 → ℝ) (r : ℕ → ℝ) (μ : ℝ)
    (hband : ∀ t, 0 < t → ∀ i, |q t i - μ| < r t) (t : ℕ) : active q r t = univ := by
  ext i
  simp only [mem_univ, iff_true]
  exact mem_active_of_forall_le (μ := fun _ => μ) (fun _ => le_rfl) hband t

end CSLibExtTest.MachineLearning.SuccessiveElimination.Phases
