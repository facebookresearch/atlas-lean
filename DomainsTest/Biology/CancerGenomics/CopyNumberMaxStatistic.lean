/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CopyNumberMaxStatistic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Numerical controls for the fixed-length window score and its permutation p-value. -/

public section

namespace DomainsTest.Biology.CancerGenomics.CopyNumberMaxStatistic

open Domains.Biology.CancerGenomics.CopyNumberMaxStatistic Finset

private theorem meanTwo {M : ℕ} (h : 2 ≤ M) (x : Fin 2 → Fin M → ℝ) (k : Fin (M - 2 + 1)) :
    windowMean 2 2 h x k = (x 0 ⟨k, by omega⟩ + x 0 ⟨k + 1, by omega⟩ +
      (x 1 ⟨k, by omega⟩ + x 1 ⟨k + 1, by omega⟩)) / 4 := by
  change (∑ n : Fin 2, ∑ j : Fin 2, x n ⟨k.val + j.val, by omega⟩) / (2 * 2 : ℝ) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- At the last start, use both probes and both rows, and divide by four, not two. -/
theorem lastWindowMean_eq_eleven_halves :
    windowMean 2 2 (M := 3) (by decide) ![![1, 2, 3], ![5, 8, 9]] 1 = 11 / 2 := by
  erw [meanTwo]
  change ((2 + 3 + (8 + 9)) / 4 : ℝ) = _
  norm_num

-- Two length-two blocks per row. The first draw puts the high blocks together on the left;
-- the second leaves them at opposite ends. Both draws keep each row's blocks intact.
private def obs : Fin 2 → Fin 4 → ℝ := fun _ => ![1, 1, 4, 4]
private def draws : Fin 2 → Fin 2 → Fin 4 → ℝ :=
  ![fun _ => ![4, 4, 1, 1], ![![4, 4, 1, 1], ![1, 1, 4, 4]]]

private theorem drawMax (i : Fin 2) :
    maxWindowMean 2 2 (M := 4) (by decide) (draws i) = ![4, 5 / 2] i := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    change Fin 3 at k
    erw [meanTwo]
    fin_cases i <;> fin_cases k <;> norm_num [draws, Matrix.cons_val]
  · apply (Finset.le_sup' _ (Finset.mem_univ 0)).trans' _
    erw [meanTwo]
    fin_cases i <;> norm_num [draws, Matrix.cons_val]

-- Only the first draw ties 4. Comparing at the observed start instead would miss that tie.
example : maxWindowPValue 2 2 (M := 4) (by decide) obs draws 2 = 2 / 3 := by
  unfold maxWindowPValue
  simp_rw [drawMax]
  erw [meanTwo, Finset.card_filter, Fin.sum_univ_two]
  norm_num [obs, Matrix.cons_val]

-- The observed score is local, not the observed maximum: both draws reach the low unit.
example : maxWindowPValue 2 2 (M := 4) (by decide) obs draws 0 = 1 := by
  unfold maxWindowPValue
  simp_rw [drawMax]
  erw [meanTwo, Finset.card_filter, Fin.sum_univ_two]
  norm_num [obs, Matrix.cons_val]

-- Only the overlapping start in the draw reaches the observed mean of 4. At the two
-- disjoint starts the means are both 2; the draw exchanges the second row's two blocks.
example : maxWindowPValue 2 2 (M := 4) (by decide)
    ![![0, 8, 0, 0], ![8, 0, 0, 0]] (T := 1) (fun _ => ![![0, 8, 0, 0], ![0, 0, 8, 0]]) 0 = 1 := by
  unfold maxWindowPValue
  have h : windowMean 2 2 (M := 4) (by decide) ![![0, 8, 0, 0], ![8, 0, 0, 0]] 0 ≤
      maxWindowMean 2 2 (M := 4) (by decide) ![![0, 8, 0, 0], ![0, 0, 8, 0]] := by
    apply (Finset.le_sup' _ (Finset.mem_univ 1)).trans' _
    erw [meanTwo, meanTwo]
    norm_num [Matrix.cons_val]
  simp [h]

-- On the deletion scale, exactly one draw matches the observed minimum, at a different start.
example : maxWindowPValue 2 2 (M := 4) (by decide) (-obs) (fun t => -(draws t)) 0 = 2 / 3 := by
  erw [maxWindowPValue_neg, Finset.card_filter, Fin.sum_univ_two]
  have hit : ∃ j, windowMean 2 2 (M := 4) (by decide) (draws 0) j ≤
      windowMean 2 2 (M := 4) (by decide) obs 0 := by
    exact ⟨2, le_rfl⟩
  have miss : ¬ ∃ j, windowMean 2 2 (M := 4) (by decide) (draws 1) j ≤
      windowMean 2 2 (M := 4) (by decide) obs 0 := by
    rintro ⟨j, hj⟩
    change Fin 3 at j
    erw [meanTwo, meanTwo] at hj
    fin_cases j <;> norm_num [draws, obs, Matrix.cons_val] at hj
  norm_num [hit, miss]

-- A single permuted matrix can miss even when both rows preserve their original blocks.
example : maxWindowPValue 2 2 (M := 4) (by decide) obs (T := 1) (fun _ => draws 1) 2 = 1 / 2 := by
  unfold maxWindowPValue
  simp only [Finset.card_filter, Fin.sum_univ_one]
  simp_rw [drawMax]
  erw [meanTwo]
  norm_num [obs, Matrix.cons_val]

-- With no draws even a selected extreme window has p = 1, including one full-width window.
example (x : Fin 1 → Fin 1 → ℝ) :
    maxWindowPValue 1 1 (M := 1) (by decide) x (T := 0) Fin.elim0 0 = 1 := by
  simp [maxWindowPValue]

end DomainsTest.Biology.CancerGenomics.CopyNumberMaxStatistic
