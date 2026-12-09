/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.KendallTau
public import MathlibExt.Probability.Statistics.Nonparametric.MaximalThresholdedKendall
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Maximal thresholded Kendall tau colocalization statistic

The retained-sample formula, attainment of the threshold maximum, and the approximation bound.

Source: S. Wang, E. T. Arena, K. W. Eliceiri and M. Yuan, "Automated and Robust Quantification
of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/TIP.2017.2763821.
Manuscript arXiv:1710.00965v1 (2017), Sections II and III-B, equations (5)–(6),
https://doi.org/10.48550/arXiv.1710.00965.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.MaximalThresholdedKendallTauWanted

open ProbabilityTheory
open MathlibExt.Probability.Statistics
open scoped BigOperators

/-- Sample Kendall tau-a on the retained indices, including ties in the denominator. -/
def retainedTau {n : ℕ} (x : Fin n → ℝ × ℝ) (I : Finset (Fin n)) : ℝ :=
  uStatistic kendallTauKernel (fun i : Fin I.card => x (I.equivFin.symm i).val)

/-- The `r`-th smallest value of a coordinate (one-based), counting repeated observations. Ranks
above `n` give `0`, and rank `0` gives the smallest value (truncated subtraction). -/
def orderStatistic {n : ℕ} (a : Fin n → ℝ) (r : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).val.map a).sort (· ≤ ·)).getD (r - 1) 0

/-- For a finite set `R` of ranks, the maximum of the standardized thresholded score
`maximalThresholdedKendall.atCutoff` at the thresholds `X_(j)`, `Y_(k)` over pairs
`(j, k) ∈ R × R`; negative infinity when `R` is empty. -/
def rankMaximum {n : ℕ} (x : Fin n → ℝ × ℝ) (R : Finset ℕ) : WithBot ℝ :=
  (R.product R).sup (fun p => maximalThresholdedKendall.atCutoff (List.ofFn x)
    (orderStatistic (fun i => (x i).1) p.1, orderStatistic (fun i => (x i).2) p.2))

/-- For `n ≥ 3`, the ranks `r` with `⌊n/2⌋ ≤ r ≤ n` such that `r = ⌊n - (1 + 1/log log n)^j⌋`
for some integer `j ≥ 1` (natural logarithm): the grid `R_n` of the source, Section III-B. -/
def approximationRanks (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (n / 2) n).filter (fun r => ∃ j : ℕ, 0 < j ∧
    (r : ℤ) = ⌊(n : ℝ) - (1 + 1 / Real.log (Real.log (n : ℝ))) ^ j⌋)

/-- The approximate maximal statistic: the maximum of the standardized thresholded score
`maximalThresholdedKendall.atCutoff` at the order-statistic thresholds of ranks in
`approximationRanks n`; negative infinity when that grid is empty. -/
def approximateTau {n : ℕ} (x : Fin n → ℝ × ℝ) : WithBot ℝ :=
  rankMaximum x (approximationRanks n)

private theorem retainedTau_formula {n : ℕ} (x : Fin n → ℝ × ℝ)
    (I : Finset (Fin n)) :
    retainedTau x I =
      (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i),
        kendallTauKernel (fun a => if a = 0 then x i else x j)) /
          ((I.card : ℝ) * ((I.card : ℝ) - 1)) := by
  classical
  rw [retainedTau, uStatistic, Nat.cast_descFactorial_two]
  congr 1
  let e := I.equivFin.symm
  have hs : (∑ f : Fin 2 ↪ Fin I.card,
      kendallTauKernel ((fun i => x (e i).val) ∘ f)) =
      ∑ p ∈ I.offDiag, kendallTauKernel (fun a => if a = 0 then x p.1 else x p.2) := by
    refine Finset.sum_bij (fun f _ => ((e (f 0)).val, (e (f 1)).val)) ?_ ?_ ?_ ?_
    · intro f _
      simp only [Finset.mem_offDiag]
      refine ⟨(e (f 0)).property, (e (f 1)).property, ?_⟩
      intro h
      have h' := e.injective (Subtype.ext h)
      exact Fin.zero_ne_one (f.injective h')
    · intro f _ g _ h
      apply Function.Embedding.ext
      intro a
      fin_cases a
      · exact e.injective (Subtype.ext (congrArg Prod.fst h))
      · exact e.injective (Subtype.ext (congrArg Prod.snd h))
    · rintro ⟨i, j⟩ hp
      rcases Finset.mem_offDiag.mp hp with ⟨hi, hj, hij⟩
      let a := I.equivFin ⟨i, hi⟩
      let b := I.equivFin ⟨j, hj⟩
      have hab : a ≠ b := by
        intro h
        exact hij (congrArg Subtype.val (I.equivFin.injective h))
      refine ⟨Function.Embedding.embFinTwo hab, Finset.mem_univ _, ?_⟩
      simp [e, a, b, Function.Embedding.embFinTwo_apply_zero,
        Function.Embedding.embFinTwo_apply_one]
    · intro f _
      simp [kendallTauKernel]
  rw [hs]
  have hd : I.offDiag = (I.product I).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp [and_assoc]
  rw [hd, Finset.sum_filter]
  trans ∑ i ∈ I, ∑ j ∈ I,
    if i ≠ j then kendallTauKernel (fun a => if a = 0 then x i else x j) else 0
  · exact Finset.sum_product I I _
  · simp [Finset.sum_filter, ne_comm]

private theorem sorted_drop_mem_iff (l : List ℝ) (hl : l.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < l.length) (a : ℝ) :
    a ∈ l.drop k ↔ a ∈ l ∧ l.getD k 0 ≤ a := by
  rw [← List.getElem_eq_getD (h := hk) 0]
  constructor
  · intro ha
    rcases List.mem_drop_iff_getElem.mp ha with ⟨j, hj, he⟩
    refine ⟨List.mem_iff_getElem.mpr ⟨k + j, by omega, he⟩, ?_⟩
    rw [← he]
    by_cases h : j = 0
    · simp [h]
    · exact hl.rel_getElem_of_lt hk (by omega) (by omega)
  · rintro ⟨ha, hka⟩
    rcases List.mem_iff_getElem.mp ha with ⟨j, hj, he⟩
    by_cases hkj : k ≤ j
    · exact List.mem_drop_iff_getElem.mpr
        ⟨j - k, by omega, by simpa [Nat.add_sub_of_le hkj] using he⟩
    · have hjk : j < k := by omega
      have hle : a ≤ l[k] := by
        rw [← he]
        exact hl.rel_getElem_of_lt hj hk hjk
      have heq : l[k] = a := le_antisymm hka hle
      exact List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simpa using heq⟩

private theorem sorted_discretize (l : List ℝ) (hl : l.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k < l.length) (t : ℝ) (ht : l.getD k 0 ≤ t)
    (hne : ∃ a ∈ l, t ≤ a) :
    ∃ c ∈ l.drop k, t ≤ c ∧ ∀ a ∈ l, (t ≤ a ↔ c ≤ a) := by
  classical
  let S := (l.drop k).toFinset.filter (fun a => t ≤ a)
  have hS : S.Nonempty := by
    rcases hne with ⟨a, ha, hta⟩
    refine ⟨a, Finset.mem_filter.mpr ⟨?_, hta⟩⟩
    exact List.mem_toFinset.mpr ((sorted_drop_mem_iff l hl k hk a).mpr ⟨ha, ht.trans hta⟩)
  have hc := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, List.mem_toFinset.mp hc.1, hc.2, ?_⟩
  intro a ha
  constructor
  · intro hta
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((sorted_drop_mem_iff l hl k hk a).mpr ⟨ha, ht.trans hta⟩), hta⟩
  · exact hc.2.trans

private theorem upperCutoffs_sorted {n : ℕ} (a : Fin n → ℝ) :
    maximalThresholdedKendall.upperCutoffs (List.ofFn a) =
      (((Finset.univ : Finset (Fin n)).val.map a).sort (· ≤ ·)).drop (n / 2 - 1) := by
  simp [maximalThresholdedKendall.upperCutoffs, Fin.univ_val_map]

private theorem cutoff_lower {n : ℕ} (a : Fin n → ℝ) (hn : 2 ≤ n) (c : ℝ)
    (hc : c ∈ maximalThresholdedKendall.upperCutoffs (List.ofFn a)) :
    orderStatistic a (n / 2) ≤ c := by
  rw [upperCutoffs_sorted] at hc
  apply ((sorted_drop_mem_iff _ (Multiset.pairwise_sort _ _) (n / 2 - 1)
    (by simp only [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ,
          Fintype.card_fin]; omega) c).mp hc).2

private theorem rank_cutoff_mem {n : ℕ} (a : Fin n → ℝ) (hn : 2 ≤ n)
    (r : ℕ) (hr : r ∈ Finset.Icc (n / 2) n) :
    orderStatistic a r ∈ maximalThresholdedKendall.upperCutoffs (List.ofFn a) := by
  rcases Finset.mem_Icc.mp hr with ⟨hrlo, hrhi⟩
  rw [upperCutoffs_sorted, orderStatistic]
  let l := ((Finset.univ : Finset (Fin n)).val.map a).sort (· ≤ ·)
  have hl : l.length = n := by simp [l]
  change l.getD (r - 1) 0 ∈ l.drop (n / 2 - 1)
  have hrn : r - 1 < l.length := by omega
  rw [← List.getElem_eq_getD (h := hrn) 0]
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨r - 1 - (n / 2 - 1), by omega, ?_⟩
  congr 1
  omega

private theorem maximal_as_sup {n : ℕ} (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n) :
    maximalThresholdedKendall (List.ofFn x) =
      (((maximalThresholdedKendall.upperCutoffs (List.ofFn fun i => (x i).1)).product
        (maximalThresholdedKendall.upperCutoffs (List.ofFn fun i => (x i).2))).map
        (maximalThresholdedKendall.atCutoff (List.ofFn x))).toFinset.sup id := by
  classical
  rw [maximalThresholdedKendall, ite_eq_right (by simpa using (not_lt.mpr hn))]
  simp only [List.map_ofFn, Function.comp_def]
  exact List.foldr_sup_eq_sup_toFinset _

private theorem data_cutoff_le {n : ℕ} (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n)
    (cX cY : ℝ)
    (hcX : cX ∈ maximalThresholdedKendall.upperCutoffs (List.ofFn fun i => (x i).1))
    (hcY : cY ∈ maximalThresholdedKendall.upperCutoffs (List.ofFn fun i => (x i).2)) :
    maximalThresholdedKendall.atCutoff (List.ofFn x) (cX, cY) ≤
      maximalThresholdedKendall (List.ofFn x) := by
  classical
  rw [maximal_as_sup x hn]
  apply Finset.le_sup (f := id)
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(cX, cY), List.mem_product.mpr ⟨hcX, hcY⟩, rfl⟩)

private theorem cutoff_discretize {n : ℕ} (a : Fin n → ℝ) (hn : 2 ≤ n)
    (t : ℝ) (ht : orderStatistic a (n / 2) ≤ t) (hne : ∃ i, t ≤ a i) :
    ∃ c ∈ maximalThresholdedKendall.upperCutoffs (List.ofFn a),
      t ≤ c ∧ ∀ i, (t ≤ a i ↔ c ≤ a i) := by
  classical
  let l := ((Finset.univ : Finset (Fin n)).val.map a).sort (· ≤ ·)
  have hl : l.length = n := by simp [l]
  have hm (i : Fin n) : a i ∈ l := by simp [l]
  have hex : ∃ b ∈ l, t ≤ b := by
    rcases hne with ⟨i, hi⟩
    exact ⟨a i, hm i, hi⟩
  rcases sorted_discretize l (Multiset.pairwise_sort _ _) (n / 2 - 1)
    (by omega) t ht hex with ⟨c, hc, htc, he⟩
  refine ⟨c, ?_, htc, fun i => he (a i) (hm i)⟩
  rw [upperCutoffs_sorted]
  exact hc

private theorem arbitrary_cutoff_le {n : ℕ} (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n)
    (tX tY : ℝ)
    (htX : orderStatistic (fun i => (x i).1) (n / 2) ≤ tX)
    (htY : orderStatistic (fun i => (x i).2) (n / 2) ≤ tY) :
    maximalThresholdedKendall.atCutoff (List.ofFn x) (tX, tY) ≤
      maximalThresholdedKendall (List.ofFn x) := by
  classical
  by_cases hx : ∃ i, tX ≤ (x i).1
  · by_cases hy : ∃ i, tY ≤ (x i).2
    · rcases cutoff_discretize (fun i => (x i).1) hn tX htX hx with ⟨cX, hcX, _, heX⟩
      rcases cutoff_discretize (fun i => (x i).2) hn tY htY hy with ⟨cY, hcY, _, heY⟩
      have hf : (List.ofFn x).filter (fun p => decide (tX ≤ p.1 ∧ tY ≤ p.2)) =
          (List.ofFn x).filter (fun p => decide (cX ≤ p.1 ∧ cY ≤ p.2)) := by
        apply List.filter_congr
        intro p hp
        rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
        simp only [heX i, heY i]
      have heq : maximalThresholdedKendall.atCutoff (List.ofFn x) (tX, tY) =
          maximalThresholdedKendall.atCutoff (List.ofFn x) (cX, cY) := by
        unfold maximalThresholdedKendall.atCutoff
        simp only [hf]
      rw [heq]
      exact data_cutoff_le x hn cX cY hcX hcY
    · have hf : (List.ofFn x).filter (fun p => decide (tX ≤ p.1 ∧ tY ≤ p.2)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
        have hi : ¬(tX ≤ (x i).1 ∧ tY ≤ (x i).2) := fun h => hy ⟨i, h.2⟩
        simp [hi]
      unfold maximalThresholdedKendall.atCutoff
      rw [hf]
      simp
  · have hf : (List.ofFn x).filter (fun p => decide (tX ≤ p.1 ∧ tY ≤ p.2)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩
      have hi : ¬(tX ≤ (x i).1 ∧ tY ≤ (x i).2) := fun h => hx ⟨i, h.1⟩
      simp [hi]
    unfold maximalThresholdedKendall.atCutoff
    rw [hf]
    simp

private theorem maximal_isGreatest {n : ℕ} (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n) :
    IsGreatest {z : WithBot ℝ | ∃ tX tY : ℝ,
      orderStatistic (fun i => (x i).1) (n / 2) ≤ tX ∧
      orderStatistic (fun i => (x i).2) (n / 2) ≤ tY ∧
      z = maximalThresholdedKendall.atCutoff (List.ofFn x) (tX, tY)}
      (maximalThresholdedKendall (List.ofFn x)) := by
  classical
  constructor
  · rw [maximal_as_sup x hn]
    let cX := orderStatistic (fun i => (x i).1) (n / 2)
    let cY := orderStatistic (fun i => (x i).2) (n / 2)
    have hr : n / 2 ∈ Finset.Icc (n / 2) n := Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self _ _⟩
    have hcX := rank_cutoff_mem (fun i => (x i).1) hn (n / 2) hr
    have hcY := rank_cutoff_mem (fun i => (x i).2) hn (n / 2) hr
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup _
      ⟨maximalThresholdedKendall.atCutoff (List.ofFn x) (cX, cY),
        List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨(cX, cY), List.mem_product.mpr ⟨hcX, hcY⟩, rfl⟩)⟩ id
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨⟨tX, tY⟩, ht, rfl⟩
    rcases List.mem_product.mp ht with ⟨htX, htY⟩
    exact ⟨tX, tY, cutoff_lower _ hn tX htX, cutoff_lower _ hn tY htY, he⟩
  · rintro z ⟨tX, tY, htX, htY, rfl⟩
    exact arbitrary_cutoff_le x hn tX tY htX htY

private theorem approximateTau_le {n : ℕ} (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n) :
    approximateTau x ≤ maximalThresholdedKendall (List.ofFn x) := by
  classical
  apply Finset.sup_le
  rintro ⟨j, k⟩ hp
  rcases Finset.mem_product.mp hp with ⟨hj, hk⟩
  exact data_cutoff_le x hn _ _
    (rank_cutoff_mem _ hn j (Finset.mem_filter.mp hj).1)
    (rank_cutoff_mem _ hn k (Finset.mem_filter.mp hk).1)

/-- **The maximal thresholded Kendall statistic and its approximation.** For `n ≥ 2` finite real
pairs, the retained-sample Kendall tau-a, for `m ≥ 2` retained observations, is the ordered sum
over distinct retained indices divided by `m(m-1)`. The imported sign-product kernel assigns
zero to ties in either coordinate.

The maximum of the standardized score `maximalThresholdedKendall.atCutoff` over thresholds at
or above the coordinate order statistics of rank `floor(n / 2)` equals the statistic
`maximalThresholdedKendall` of the sample: it is attained and bounds every admissible threshold
score. For `n ≥ 3`, `log(log n)` is positive, `approximateTau` restricts the maximum to the grid
`approximationRanks` and so is at most the exact statistic, and it is negative infinity for an
empty grid.

Source: S. Wang, E. T. Arena, K. W. Eliceiri and M. Yuan, "Automated and Robust Quantification
of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach",
IEEE Transactions on Image Processing 27 (2018), 622–636,
https://doi.org/10.1109/TIP.2017.2763821.
Manuscript arXiv:1710.00965v1 (2017), Sections II and III-B, equations (5)–(6),
https://doi.org/10.48550/arXiv.1710.00965. -/
public theorem maximalTau_spec (n : ℕ) (x : Fin n → ℝ × ℝ) (hn : 2 ≤ n) :
    (∀ I : Finset (Fin n), 2 ≤ I.card →
      retainedTau x I =
        (∑ i ∈ I, ∑ j ∈ I.filter (fun j => j ≠ i),
          kendallTauKernel (fun a => if a = 0 then x i else x j)) /
            ((I.card : ℝ) * ((I.card : ℝ) - 1))) ∧
    IsGreatest {z : WithBot ℝ | ∃ tX tY : ℝ,
      orderStatistic (fun i => (x i).1) (n / 2) ≤ tX ∧
      orderStatistic (fun i => (x i).2) (n / 2) ≤ tY ∧
      z = maximalThresholdedKendall.atCutoff (List.ofFn x) (tX, tY)}
      (maximalThresholdedKendall (List.ofFn x)) ∧
    (∀ (_hn3 : 3 ≤ n),
      0 < Real.log (Real.log (n : ℝ)) ∧
      approximateTau x ≤ maximalThresholdedKendall (List.ofFn x) ∧
      (approximationRanks n = ∅ → approximateTau x = ⊥))
    := by
  refine ⟨fun I _ => retainedTau_formula x I, maximal_isGreatest x hn, ?_⟩
  intro hn3
  refine ⟨Real.log_pos ?_, approximateTau_le x hn, ?_⟩
  · apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn3)
  · intro h
    simp [approximateTau, rankMaximum, h]

end WantedExt.Biology.MaximalThresholdedKendallTauWanted
