/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.TherapeuticWindowBolus
import Mathlib.Tactic.NormNum

/-!
# Tests for therapeutic-window feasibility under periodic bolus dosing

For volume `2`, elimination rate `1` and concentration window `[1, 4]`, the period
`log 2` has feasible dose interval `[2, 4]`, the period `log 8` is infeasible, and
at the maximal period `log 4` both dose bounds equal `6`.

## References

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics: Concepts
  and Applications*, 4th ed., Lippincott Williams & Wilkins (2011), Chapter 11,
  <https://www.worldcat.org/oclc/641536410>.
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed., Marcel Dekker (1982),
  Chapter 3, <https://www.worldcat.org/oclc/8430431>.
-/

open Real Set WantedExt.Biology.TherapeuticWindowBolus

namespace DomainsTest.Biology.Biophysics.TherapeuticWindowBolus

example :
    (∀ D : ℝ, 0 < D →
      ((∀ u ∈ Ico 0 (log 2),
        1 ≤ steadyStateConc 2 1 (log 2) D u ∧ steadyStateConc 2 1 (log 2) D u ≤ 4) ↔
        2 ≤ D ∧ D ≤ 4)) ∧
    (∀ u ∈ Ico 0 (log 2),
      1 ≤ steadyStateConc 2 1 (log 2) 3 u ∧ steadyStateConc 2 1 (log 2) 3 u ≤ 4) ∧
    ¬ (∀ u ∈ Ico 0 (log 2),
      1 ≤ steadyStateConc 2 1 (log 2) 1 u ∧ steadyStateConc 2 1 (log 2) 1 u ≤ 4) := by
  have h := therapeuticWindow_bolus_feasibility (V := 2) (k := 1) (τ := log 2)
    (Cmin := 1) (Cmax := 4) (by norm_num) (by norm_num)
    (log_pos (by norm_num)) (by norm_num) (by norm_num)
  have ht : log 2 ≤ maxDosingInterval 1 1 4 := by
    simpa [maxDosingInterval] using log_le_log (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≤ 4)
  have hb := (h.2.1 ht).1
  have he : exp (-log 2) = (2 : ℝ)⁻¹ := by
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num only [one_mul, neg_one_mul, exp_log (by norm_num : (0 : ℝ) < 2), he] at hb
  exact ⟨hb, (hb 3 (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
    fun hd ↦ (by norm_num : ¬ ((2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 4)) ((hb 1 (by norm_num)).mp hd)⟩

example : ¬ ∃ D : ℝ, 0 < D ∧ ∀ u ∈ Ico 0 (log 8),
    1 ≤ steadyStateConc 2 1 (log 8) D u ∧ steadyStateConc 2 1 (log 8) D u ≤ 4 := by
  have h := therapeuticWindow_bolus_feasibility (V := 2) (k := 1) (τ := log 8)
    (Cmin := 1) (Cmax := 4) (by norm_num) (by norm_num)
    (log_pos (by norm_num)) (by norm_num) (by norm_num)
  intro hd
  have ht := h.1.mp hd
  have hlt : log 4 < log 8 := log_lt_log (by norm_num) (by norm_num)
  exact (not_le_of_gt hlt) (by simpa [maxDosingInterval] using ht)

example :
    2 * 1 * (exp (1 * log 4) - 1) = (6 : ℝ) ∧
    2 * 4 * (1 - exp (-1 * log 4)) = (6 : ℝ) ∧
    (∀ D : ℝ, 0 < D →
      ((∀ u ∈ Ico 0 (log 4),
        1 ≤ steadyStateConc 2 1 (log 4) D u ∧ steadyStateConc 2 1 (log 4) D u ≤ 4) ↔
        D = 6)) := by
  have h := therapeuticWindow_bolus_feasibility (V := 2) (k := 1) (τ := log 4)
    (Cmin := 1) (Cmax := 4) (by norm_num) (by norm_num)
    (log_pos (by norm_num)) (by norm_num) (by norm_num)
  have ht : log 4 = maxDosingInterval 1 1 4 := by simp [maxDosingInterval]
  have he := h.2.2 ht
  have hr : (2 : ℝ) * (4 - 1) = 6 := by norm_num
  rw [hr] at he
  refine ⟨he.1, he.2, fun D hD ↦ ?_⟩
  have hb := (h.2.1 ht.le).1 D hD
  rw [he.1, he.2] at hb
  exact hb.trans ⟨fun hd ↦ le_antisymm hd.2 hd.1, fun hd ↦ by simp [hd]⟩

end DomainsTest.Biology.Biophysics.TherapeuticWindowBolus
