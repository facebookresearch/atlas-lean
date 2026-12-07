/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.Probability.Statistics.SplitConformal

/-!
# Max-statistic permutation p-values for copy-number units

The inputs are numerical matrices after thresholding: one observed matrix and one per
within-sample relocation of the already identified units. Neither segmentation nor the sampling
of relocations is part of the statistic. A replicate is scanned at *every* start of a window of
the observed length, including windows crossing unit boundaries. For amplifications use the
thresholded ratios; for deletions use the negatives of the deletion ratios (a left-tail test).

We use zero-based probe indices, `N > 0` samples and `0 < L ≤ M` probes per window. The null
hypothesis for the simultaneous error bound is exchangeability of the observed and resampled
matrices; it is not asserted for an arbitrary resampling scheme. The bound is for one length and
one tail, not a simultaneous adjustment over lengths or tails.

## References

* X. Yuan et al., *Genome-wide identification of significant aberrations in cancer genome*,
  BMC Genomics 13, 342 (2012), equations (3)–(4) and Algorithm 1.
  <https://doi.org/10.1186/1471-2164-13-342>
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberMaxStatistic

open Finset MeasureTheory
open MathlibExt.Probability.Statistics

variable (N L : ℕ+) {M : ℕ} (hLM : (L : ℕ) ≤ M)

/-- The mean thresholded ratio over all samples and the `L` consecutive probes starting at `k`. -/
noncomputable def windowMean (x : Fin (N : ℕ) → Fin M → ℝ) (k : Fin (M - L + 1)) : ℝ :=
  (∑ n, ∑ j : Fin (L : ℕ), x n ⟨k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩) /
    ((L : ℕ) * (N : ℕ) : ℝ)

/-- The largest window mean at a fixed length, over all `M - L + 1` admissible starts. -/
noncomputable def maxWindowMean (x : Fin (N : ℕ) → Fin M → ℝ) : ℝ :=
  univ.sup' univ_nonempty (windowMean N L hLM x)

/-- The adjusted p-value of an observed window at `k`. Count each resampled matrix once if its
largest length-`L` mean reaches the *observed window's* mean, ties included. Counting the
observation as one additional draw gives `(1 + count) / (T + 1)`, including when `T = 0`. -/
noncomputable def maxWindowPValue {T : ℕ} (x : Fin (N : ℕ) → Fin M → ℝ)
    (draw : Fin T → Fin (N : ℕ) → Fin M → ℝ) (k : Fin (M - L + 1)) : ℝ :=
  (1 + ((univ.filter fun t => windowMean N L hLM x k ≤ maxWindowMean N L hLM (draw t)).card : ℝ)) /
    (T + 1)

/-- For every admissible window start `k` and any number `T` of draws, the adjusted p-value lies
in the closed interval `[1 / (T + 1), 1]`. The lower endpoint occurs when all draw maxima are
strictly below the observed window mean; the upper endpoint occurs when all are at least as high. -/
theorem maxWindowPValue_mem_Icc {T : ℕ} (x : Fin (N : ℕ) → Fin M → ℝ)
    (draw : Fin T → Fin (N : ℕ) → Fin M → ℝ) (k : Fin (M - L + 1)) :
    maxWindowPValue N L hLM x draw k ∈ Set.Icc (1 / (T + 1 : ℝ)) 1 := by
  unfold maxWindowPValue
  have hT : (0 : ℝ) < T + 1 := by positivity
  refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hT.le,
    (div_le_one hT).mpr ?_⟩
  have hc := (univ.filter fun t =>
    windowMean N L hLM x k ≤ maxWindowMean N L hLM (draw t)).card_le_univ
  rw [Fintype.card_fin] at hc
  rw [add_comm (1 : ℝ)]
  gcongr

/-- Negating the observed matrix and all `T` draws gives the deletion left-tail p-value
`(1 + c) / (T + 1)`. Here `c` counts draws whose minimum length-`L` window mean is less than or
equal to the observed window mean at `k`. Each such draw counts once, including ties. -/
theorem maxWindowPValue_neg {T : ℕ} (x : Fin (N : ℕ) → Fin M → ℝ)
    (draw : Fin T → Fin (N : ℕ) → Fin M → ℝ) (k : Fin (M - L + 1)) :
    maxWindowPValue N L hLM (-x) (fun t => -(draw t)) k =
      (1 + ((univ.filter fun t => ∃ j, windowMean N L hLM (draw t) j ≤
        windowMean N L hLM x k).card : ℝ)) / (T + 1) := by
  have neg_mean (y : Fin (N : ℕ) → Fin M → ℝ) (j : Fin (M - L + 1)) :
      windowMean N L hLM (-y) j = -windowMean N L hLM y j := by
    simp [windowMean, Finset.sum_neg_distrib, neg_div]
  simp [maxWindowPValue, maxWindowMean, Finset.le_sup'_iff, neg_mean]

private theorem measurable_maxWindowMean : Measurable (maxWindowMean N L hLM) := by
  have h (k : Fin (M - L + 1)) : Measurable (fun x => windowMean N L hLM x k) := by
    unfold windowMean
    refine Measurable.div_const (Finset.measurable_sum _ fun n _ => ?_) _
    exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply _).comp (measurable_pi_apply n)
  convert Finset.measurable_sup' (s := univ) univ_nonempty (fun k _ => h k) using 1
  funext x
  exact (Finset.sup'_apply univ_nonempty (fun k x => windowMean N L hLM x k) x).symm

open scoped SplitConformal

private theorem rankPValue_le {T : ℕ} (z : Fin (T + 1) → ℝ) {a : ℝ} (ha : a ≤ z (Fin.last T)) :
    MultipleTesting.permutationPValue (Equiv.Perm (Fin (T + 1))) (fun v => v (Fin.last T)) z ≤
      (1 + ((univ.filter fun i : Fin T => a ≤ z i.castSucc).card : ℝ)) / (T + 1) := by
  rw [SplitConformal.permutationPValue_eval_last]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have partition := univ.card_filter_add_card_filter_not
    (fun i : Fin T => z i.castSucc < z (Fin.last T))
  simp only [not_lt, card_univ, Fintype.card_fin] at partition
  have subset : (univ.filter fun i : Fin T => z (Fin.last T) ≤ z i.castSucc) ⊆
      (univ.filter fun i : Fin T => a ≤ z i.castSucc) :=
    fun _ hi => mem_filter.mpr ⟨mem_univ _, ha.trans (mem_filter.mp hi).2⟩
  unfold SplitConformal.strictLowerCount
  have hcount := card_le_card subset
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show T + 1 ≤ 1 + (univ.filter fun i : Fin T => a ≤ z i.castSucc).card +
      (univ.filter fun i : Fin T => z i.castSucc < z (Fin.last T)).card by omega)

/-- Under the complete null, suppose the joint law of the `T` resampled matrices and the
observed matrix (last coordinate) is invariant under relabeling these `T + 1` matrices. Then the
probability that *any* length-`L` window has an adjusted p-value at most `α ∈ [0,1]` is at most
`α`. In particular this covers even a data-dependent subset of observed units of that length. -/
theorem measure_exists_maxWindowPValue_le {T : ℕ}
    (μ : Measure (Fin (T + 1) → Fin (N : ℕ) → Fin M → ℝ)) [IsProbabilityMeasure μ]
    (hexch : ∀ σ : Equiv.Perm (Fin (T + 1)), μ.map (fun x => x ∘ σ) = μ)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    μ {x | ∃ k, maxWindowPValue N L hLM (x (Fin.last T)) (fun i => x i.castSucc) k ≤ α} ≤
      ENNReal.ofReal α := by
  let stat := fun x : Fin (T + 1) → Fin (N : ℕ) → Fin M → ℝ =>
    maxWindowMean N L hLM (x (Fin.last T))
  have := SplitConformal.smulInvariantMeasure_of_map_comp_eq hexch
  have hvalid := MultipleTesting.isValidPValue_permutationPValue (G := Equiv.Perm (Fin (T + 1))) μ
    (fun σ => Measurable.of_eval fun i => measurable_pi_apply (σ⁻¹ i))
    (T := stat) ((measurable_maxWindowMean N L hLM).comp (measurable_pi_apply _))
  apply le_trans (measure_mono _) (hvalid α hα)
  rintro x ⟨k, hk⟩
  apply le_trans _ hk
  exact rankPValue_le (fun i => maxWindowMean N L hLM (x i))
    (univ.le_sup' (windowMean N L hLM (x (Fin.last T))) (mem_univ k))

end Domains.Biology.CancerGenomics.CopyNumberMaxStatistic
