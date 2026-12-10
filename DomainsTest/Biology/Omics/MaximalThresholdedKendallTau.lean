/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.MaximalThresholdedKendallTau

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the maximal thresholded Kendall tau statistic

Concordant, discordant, and tied samples exercise the retained-sample formula and the threshold
maximum. Further corollaries exercise logarithmic positivity and the approximation clauses.

Source: S. Wang, E. T. Arena, K. W. Eliceiri and M. Yuan, "Automated and Robust Quantification
of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/TIP.2017.2763821.
Manuscript arXiv:1710.00965v1 (2017), Sections II and III-B, equations (5)–(6),
https://doi.org/10.48550/arXiv.1710.00965.
-/

public section

namespace DomainsTest.Biology.MaximalThresholdedKendallTau

open WantedExt.Biology.MaximalThresholdedKendallTauWanted
open MathlibExt.Probability.Statistics
open ProbabilityTheory
open scoped BigOperators

private def concordant : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (2, 2), (3, 3)]
private def discordant : Fin 4 → ℝ × ℝ := ![(0, 3), (1, 2), (2, 1), (3, 0)]
private def tied : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 1), (1, 2), (3, 3)]

private theorem concordant_list : List.ofFn concordant = [(0, 0), (1, 1), (2, 2), (3, 3)] := by
  rfl

private theorem discordant_list : List.ofFn discordant = [(0, 3), (1, 2), (2, 1), (3, 0)] := by
  rfl

/-- Three concordant retained observations have Kendall tau one. -/
theorem concordant_retained_tau :
    retainedTau (![(0, 0), (1, 1), (2, 2), (3, 3)] : Fin 4 → ℝ × ℝ) {0, 1, 2} = 1 := by
  change retainedTau concordant {0, 1, 2} = 1
  rw [(maximalTau_spec 4 concordant (by norm_num)).1 _ (by norm_num)]
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton,
    concordant, kendallTauKernel, Real.sign]

example : retainedTau discordant {0, 1, 2} = -1 := by
  rw [(maximalTau_spec 4 discordant (by norm_num)).1 _ (by norm_num)]
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton,
    discordant, kendallTauKernel, Real.sign]

example : retainedTau tied {0, 1, 2} = 2 / 3 := by
  rw [(maximalTau_spec 4 tied (by norm_num)).1 _ (by norm_num)]
  norm_num [Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton,
    tied, kendallTauKernel, Real.sign]

private theorem concordant_cutoff_two :
    maximalThresholdedKendall.atCutoff (List.ofFn concordant) (2, 2) = (1 : WithBot ℝ) := by
  rw [concordant_list]
  norm_num [maximalThresholdedKendall.atCutoff, maximalThresholdedKendall.orientation,
    List.offDiag]

example : maximalThresholdedKendall.atCutoff (List.ofFn concordant) (3, 3) = ⊥ := by
  rw [concordant_list]
  norm_num [maximalThresholdedKendall.atCutoff]

example : maximalThresholdedKendall.atCutoff (List.ofFn concordant) (4, 4) = ⊥ := by
  rw [concordant_list]
  norm_num [maximalThresholdedKendall.atCutoff]

private theorem discordant_maximal :
    maximalThresholdedKendall (List.ofFn discordant) = (((-1 : ℝ) : WithBot ℝ)) := by
  rw [discordant_list]
  have hs : ([0, 1, 2, 3] : List ℝ).Pairwise (· ≤ ·) := by
    norm_num [List.pairwise_cons]
  have hx := List.mergeSort_eq_self (· ≤ ·) hs
  have hy : ([3, 2, 1, 0] : List ℝ).mergeSort (fun a b => decide (a ≤ b)) = [0, 1, 2, 3] := by
    exact List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _) hs
      ((List.mergeSort_perm _ _).trans (List.reverse_perm ([0, 1, 2, 3] : List ℝ)))
  norm_num [maximalThresholdedKendall, maximalThresholdedKendall.upperCutoffs, hx, hy, List.product,
    maximalThresholdedKendall.atCutoff, maximalThresholdedKendall.orientation,
    List.offDiag]

example : (1 : WithBot ℝ) ≤ maximalThresholdedKendall (List.ofFn concordant) := by
  have hs : ([0, 1, 2, 3] : List ℝ).Pairwise (· ≤ ·) := by
    norm_num [List.pairwise_cons]
  have hsort := List.mergeSort_eq_self (· ≤ ·) hs
  apply (maximalTau_spec 4 concordant (by norm_num)).2.1.2
  refine ⟨2, 2, ?_, ?_, concordant_cutoff_two.symm⟩
  · norm_num [orderStatistic, concordant, Fin.univ_val_map, hsort]
  · norm_num [orderStatistic, concordant, Fin.univ_val_map, hsort]

example : ∃ tX tY : ℝ,
    orderStatistic (fun i => (discordant i).1) 2 ≤ tX ∧
    orderStatistic (fun i => (discordant i).2) 2 ≤ tY ∧
    maximalThresholdedKendall.atCutoff (List.ofFn discordant) (tX, tY) =
      (((-1 : ℝ) : WithBot ℝ)) := by
  obtain ⟨tX, tY, htX, htY, h⟩ := (maximalTau_spec 4 discordant (by norm_num)).2.1.1
  exact ⟨tX, tY, htX, htY, h.symm.trans discordant_maximal⟩

example : 0 < Real.log (Real.log (4 : ℝ)) := by
  exact ((maximalTau_spec 4 tied (by norm_num)).2.2 (by norm_num)).1

example : approximateTau tied ≤ maximalThresholdedKendall (List.ofFn tied) := by
  exact ((maximalTau_spec 4 tied (by norm_num)).2.2 (by norm_num)).2.1

private def largerConcordant : Fin 64 → ℝ × ℝ := fun i => ((i : ℕ), (i : ℕ))

private theorem approximation_rank_sixty_four : 62 ∈ approximationRanks 64 := by
  classical
  have hl4 : 1 < Real.log (4 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    exact Real.exp_one_lt_three.trans (by norm_num)
  have hl64 : 3 < Real.log (64 : ℝ) := by
    have he : Real.log (64 : ℝ) = 3 * Real.log (4 : ℝ) := by
      convert Real.log_pow (4 : ℝ) 3 using 1
      norm_num
    rw [he]
    linarith
  have hll : 1 < Real.log (Real.log (64 : ℝ)) := by
    apply (Real.lt_log_iff_exp_lt (by linarith)).mpr
    exact Real.exp_one_lt_three.trans hl64
  have hi : 0 < (Real.log (Real.log (64 : ℝ)))⁻¹ := by positivity
  have hi1 : (Real.log (Real.log (64 : ℝ)))⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hll
  apply Finset.mem_filter.mpr
  refine ⟨by norm_num, 1, by norm_num, ?_⟩
  simp only [Nat.cast_ofNat, pow_one]
  symm
  apply Int.floor_eq_iff.mpr
  constructor <;> norm_num <;> linarith

example : (approximationRanks 64).Nonempty ∧
    approximateTau largerConcordant ≤ maximalThresholdedKendall (List.ofFn largerConcordant) := by
  refine ⟨⟨62, approximation_rank_sixty_four⟩, ?_⟩
  exact ((maximalTau_spec 64 _ (by norm_num)).2.2 (by norm_num)).2.1

private theorem approximationRanks_three_empty : approximationRanks 3 = ∅ := by
  classical
  have hpos : 0 < Real.log (Real.log (3 : ℝ)) :=
    ((maximalTau_spec 3 (![(0, 0), (1, 2), (2, 1)]) (by norm_num)).2.2 (by norm_num)).1
  have hl3 : Real.log (3 : ℝ) < 2 := by
    have h := Real.log_lt_sub_one_of_pos (x := 3) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hlt : Real.log (Real.log (3 : ℝ)) < 1 := by
    apply (Real.log_lt_log (Real.log_pos (by norm_num : (1 : ℝ) < 3)) hl3).trans
    have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hb : 2 < 1 + 1 / Real.log (Real.log (3 : ℝ)) := by
    have hi := one_lt_one_div hpos hlt
    linarith
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  rcases Finset.mem_filter.mp hr with ⟨hranks, j, hj, he⟩
  have hp := le_self_pow₀ (by linarith : 1 ≤ 1 + 1 / Real.log (Real.log (3 : ℝ)))
    (Nat.ne_of_gt hj)
  have hf : ⌊(3 : ℝ) - (1 + 1 / Real.log (Real.log (3 : ℝ))) ^ j⌋ < (1 : ℤ) := by
    apply Int.floor_lt.mpr
    simp only [Int.cast_one]
    linarith
  have hr1 : 1 ≤ r := by simpa using (Finset.mem_Icc.mp hranks).1
  simp only [Nat.cast_ofNat] at he
  rw [← he] at hf
  exact (not_lt_of_ge (by exact_mod_cast hr1)) hf

example : approximateTau (![(0, 0), (1, 2), (2, 1)] : Fin 3 → ℝ × ℝ) = ⊥ := by
  exact ((maximalTau_spec 3 _ (by norm_num)).2.2 (by norm_num)).2.2
    approximationRanks_three_empty

end DomainsTest.Biology.MaximalThresholdedKendallTau
