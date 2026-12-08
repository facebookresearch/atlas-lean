/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QueueOccupancyInitialBacklog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite-window queue occupancy regressions -/

open MeasureTheory Set

private def arrivals : Fin 5 → ℝ := ![-2, 2, 6, -1, 3]
private def departures : Fin 5 → ℝ := ![1, 5, 7, 0, 3]

-- The five stays cover a backlog, a stay straddling the horizon, a future arrival,
-- a departure at zero and a zero-length stay. On [0,4) there is never more than one customer.
private theorem occupancy_on_window {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 4) :
    ({i | arrivals i ≤ s ∧ s < departures i}.ncard : ℝ) =
      (Ico (0 : ℝ) 1 ∪ Ico 2 4).indicator (fun _ => (1 : ℝ)) s := by
  obtain ⟨h0, h4⟩ := hs
  by_cases h1 : s < 1
  · have hset : {i | arrivals i ≤ s ∧ s < departures i} = ({0} : Set (Fin 5)) := by
      ext i
      fin_cases i <;> norm_num [arrivals, departures] <;> grind
    have hmem : s ∈ Ico (0 : ℝ) 1 ∪ Ico 2 4 := Or.inl ⟨h0, h1⟩
    simp [hset, hmem]
  · by_cases h2 : 2 ≤ s
    · have hset : {i | arrivals i ≤ s ∧ s < departures i} = ({1} : Set (Fin 5)) := by
        ext i
        fin_cases i <;> norm_num [arrivals, departures] <;> grind
      have hmem : s ∈ Ico (0 : ℝ) 1 ∪ Ico 2 4 := Or.inr ⟨h2, h4⟩
      simp [hset, hmem]
    · have hset : {i | arrivals i ≤ s ∧ s < departures i} = ∅ := by
        ext i
        fin_cases i <;> norm_num [arrivals, departures] <;> grind
      have hnot : s ∉ Ico (0 : ℝ) 1 ∪ Ico 2 4 := fun h => h.elim (h1 ∘ And.right) (h2 ∘ And.left)
      simp [hset, hnot]

-- Integrate the concrete piecewise-constant path independently of the new identity.
example : (∫ s in (0 : ℝ)..4, ({i | arrivals i ≤ s ∧ s < departures i}.ncard : ℝ)) = 3 := by
  let active := Ico (0 : ℝ) 1 ∪ Ico 2 4
  have hsub : active ⊆ Ico 0 4 := by
    rintro s (h | h)
    · exact ⟨h.1, h.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 2).trans h.1, h.2⟩
  have hdisj : Disjoint (Ico (0 : ℝ) 1) (Ico 2 4) := by
    rw [Set.disjoint_left]
    intro s h h'
    exact (not_le_of_gt (h.2.trans (by norm_num))) h'.1
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ s in Ico (0 : ℝ) 4, active.indicator (fun _ => (1 : ℝ)) s :=
      setIntegral_congr_fun measurableSet_Ico (fun _ hs => occupancy_on_window hs)
    _ = 3 := by
      rw [setIntegral_indicator (measurableSet_Ico.union measurableSet_Ico),
        inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one]
      change volume.real (Ico (0 : ℝ) 1 ∪ Ico 2 4) = 3
      rw [measureReal_union hdisj measurableSet_Ico (by simp [Real.volume_Ico])
        (by simp [Real.volume_Ico])]
      norm_num [Real.volume_real_Ico, max_def]

-- Overlapping stays count with multiplicity: both customers are present throughout [0,1).
example : (∫ s in (0 : ℝ)..1, ({i : Fin 2 | -(i.val : ℝ) ≤ s ∧ s < 1}.ncard : ℝ)) = 2 := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc]
  calc
    _ = ∫ _ in Ico (0 : ℝ) 1, (2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro s hs
      have hset : {i : Fin 2 | -(i.val : ℝ) ≤ s ∧ s < 1} = univ := by
        ext i
        have hi : -(i.val : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg _)
        simp [hi.trans hs.1, hs.2]
      simp [hset]
    _ = 2 := by norm_num [setIntegral_const, Real.volume_real_Ico, smul_eq_mul]

-- Compute the clipped lengths for the same mixed example without using the theorem.
private theorem clipped_lengths : (∑ i, max 0 (min (departures i) 4 - max (arrivals i) 0)) = 3 := by
  norm_num [Fin.sum_univ_succ, arrivals, departures, max_def, min_def]

-- Both sums give three: an arrival at T adds zero, and a later arrival is omitted.
example :
    let a : Fin 4 → ℝ := ![0, 2, 4, 6]
    let d : Fin 4 → ℝ := ![1, 5, 7, 9]
    (∑ i, max 0 (min (d i) 4 - max (a i) 0)) = 3 ∧
      (∑ i with a i ≤ 4, min (d i - a i) (4 - a i)) = 3 := by
  dsimp only
  rw [Finset.sum_filter]
  constructor <;> norm_num [Fin.sum_univ_succ, max_def, min_def]

-- The integral and each summand vanish at a zero horizon, even for a customer present at zero.
example :
    (∫ s in (0 : ℝ)..0, ({i | arrivals i ≤ s ∧ s < departures i}.ncard : ℝ)) = 0 ∧
      (∑ i, max 0 (min (departures i) 0 - max (arrivals i) 0)) = 0 := by
  refine ⟨by simp, Finset.sum_eq_zero fun i _ => ?_⟩
  exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (le_max_right _ _)))

-- No nonemptiness assumption is needed: an empty type has zero occupancy and an empty sum.
example (a d : Fin 0 → ℝ) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, ({i | a i ≤ s ∧ s < d i}.ncard : ℝ)) = 0 ∧
      (∑ i, max 0 (min (d i) T - max (a i) 0)) = 0 := by
  have hempty (s : ℝ) : {i | a i ≤ s ∧ s < d i} = ∅ := by
    ext i
    exact Fin.elim0 i
  simp [hempty]

-- A downstream client can obtain the area for the signed sample path from the public formula.
example : (∫ s in (0 : ℝ)..4, ({i | arrivals i ≤ s ∧ s < departures i}.ncard : ℝ)) = 3 := by
  have had (i : Fin 5) : arrivals i ≤ departures i := by
    fin_cases i <;> norm_num [arrivals, departures]
  exact (MetaMathlibExt.integral_queueOccupancy_with_initial_backlog arrivals departures had
    (T := 4) (by norm_num)).1.trans clipped_lengths
