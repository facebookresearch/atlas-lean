/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Phases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Successive elimination phase tests

Checks of the surviving sets and sample counts on concrete inputs and edge cases: with a single
arm, the arm survives every phase and no phase draws a sample; with zero radii every arm is removed
in the first phase, so `active_nonempty` needs positive radii; two arms of equal mean both survive
every phase under the bands; on two arms with exact estimates and gap four times the radius, the
worse arm is removed in the first phase and the two samples drawn meet the bound
`2 * ∑ i ∈ univ.erase best, c i` with equality; and the bounds on three arms.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination.Phases

open Finset Cslib.MachineLearning.SuccessiveElimination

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

/-- The first sample-count bound on three arms with arm `0` best. -/
example (q : ℕ → Fin 3 → ℝ) (r : ℕ → ℝ) (μ : Fin 3 → ℝ) (hbest : ∀ j, μ j ≤ μ 0)
    (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t) (c : Fin 3 → ℕ)
    (hc : ∀ i, i ≠ 0 → 0 < c i ∧ 4 * r (c i) ≤ μ 0 - μ i) (T : ℕ) :
    samplesThrough q r T ≤ c 1 + c 2 + max (c 1) (c 2) := by
  have h := samplesThrough_le_sum_add_sup hbest hband c hc T
  have he : univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [he] at h
  simpa using h

/-- On three arms with arm `0` best, the arms `1` and `2` are sampled at most `c 1` and `c 2`
times, and from the larger cutoff on no sample is drawn. -/
example (q : ℕ → Fin 3 → ℝ) (r : ℕ → ℝ) (μ : Fin 3 → ℝ) (hbest : ∀ j, μ j ≤ μ 0)
    (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t) (c : Fin 3 → ℕ)
    (hc : ∀ i, i ≠ 0 → 0 < c i ∧ 4 * r (c i) ≤ μ 0 - μ i) (T : ℕ) :
    armSamplesThrough q r T 1 ≤ c 1 ∧ armSamplesThrough q r T 2 ≤ c 2 ∧
      samplesThrough q r (T + max (c 1) (c 2)) = samplesThrough q r (max (c 1) (c 2)) := by
  have he : (univ.erase (0 : Fin 3)).sup c = max (c 1) (c 2) := by
    rw [show univ.erase (0 : Fin 3) = {1, 2} by decide]
    simp
  refine ⟨armSamplesThrough_le_cutoff hbest hband (hc 1 (by decide)).1 (hc 1 (by decide)).2 T,
    armSamplesThrough_le_cutoff hbest hband (hc 2 (by decide)).1 (hc 2 (by decide)).2 T, ?_⟩
  rw [← he]
  exact samplesThrough_eq_sup hbest hband c hc (Nat.le_add_left _ _)

end CSLibExtTest.MachineLearning.SuccessiveElimination.Phases
