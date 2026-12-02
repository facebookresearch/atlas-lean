/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Clamp
import Mathlib.Tactic.Linarith

/-!
# GuacaMol top-1/10/100 goal-directed score

For a real sequence `s`, the mean of its first `k` entries decreases with `k` whenever `s` is
antitone and the cutoffs satisfy `0 < k₁ ≤ k₂`. The GuacaMol benchmark averages the first score,
the first ten scores' mean and all hundred scores' mean. Its input is already ranked: index `0`
is the best of a full hundred. The formula does not select, deduplicate or pad proposals.

The formula itself accepts arbitrary real vectors and is pointwise monotone. For an antitone
vector, the hundred-score mean is at most the ten-score mean, which is at most the first score;
the aggregate lies between the hundred-score mean and the first score. If all scores are in
`[0, 1]`, so are the three components and the aggregate. With just the upper bound `s i ≤ 1`,
the aggregate is one exactly when every score is one; with just `0 ≤ s i`, it is zero exactly
when every score is zero. One leading unit score followed by zeros gives exactly `37 / 100`.

Source: Brown, Fiscato, Segler and Vaucher, *GuacaMol: Benchmarking Models for de Novo Molecular
Design* (2019), goal-directed benchmarks, <https://doi.org/10.1021/acs.jcim.8b00839>.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.TopKAggregatedScore

/-- For any real sequence `s` and natural `k > 0`, the sum of the first `k` scores divided by
`k`. At `k = 0` the formula is zero. Neither sorting nor the benchmark range `[0, 1]` is needed. -/
noncomputable def topKMean (s : ℕ → ℝ) (k : ℕ) : ℝ := (∑ i ∈ Finset.range k, s i) / k

/-- If `s` is antitone and `0 < k₁ ≤ k₂`, the first `k₂` real scores have mean at most the
mean of the first `k₁`. No benchmark bound `s i ∈ [0, 1]` is needed. -/
theorem topKMean_antitone {s : ℕ → ℝ} (hs : Antitone s) {k₁ k₂ : ℕ}
    (hpos : 0 < k₁) (hle : k₁ ≤ k₂) : topKMean s k₂ ≤ topKMean s k₁ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans ?_ ih
    have hsum := Finset.sum_le_sum (s := Finset.range k) (f := fun _ => s k) (g := s)
      fun i hi => hs (Finset.mem_range.mp hi).le
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h : (0 : ℝ) < k := by exact_mod_cast hpos.trans_le hk
    unfold topKMean
    rw [Nat.cast_succ, div_le_div_iff₀ (by linarith) h, Finset.sum_range_succ]
    linarith only [hsum]

/-- On any real vector of length one hundred, sum entries `0` through `9` and divide by ten.
These are the ten best scores if the vector is antitone; no `[0, 1]` assumption is needed. -/
noncomputable def top10Mean (s : Fin 100 → ℝ) : ℝ :=
  (∑ i : Fin 10, s (i.castLE (by decide))) / 10

/-- On any real vector of length one hundred, sum all entries and divide by one hundred.
Neither ranking nor the benchmark range `[0, 1]` is required for this mean. -/
noncomputable def top100Mean (s : Fin 100 → ℝ) : ℝ := (∑ i, s i) / 100

/-- For any hundred real scores `s`, the arithmetic mean of `s 0`, `top10Mean s` and
`top100Mean s`. In the benchmark `s` is antitone with values in `[0, 1]`; the formula itself
requires neither hypothesis. -/
noncomputable def guacaMolTopKScore (s : Fin 100 → ℝ) : ℝ :=
  (s 0 + top10Mean s + top100Mean s) / 3

private theorem topKMean_clamp (s : Fin 100 → ℝ) {k : ℕ} (hk : k ≤ 100) :
    topKMean (fun n => s (Fin.clamp n 99)) k = (∑ i : Fin k, s (i.castLE hk)) / k := by
  unfold topKMean
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg s
  exact Fin.ext (min_eq_left (by omega : i.val ≤ 99))

/-- For any antitone vector of one hundred real scores, the full mean is at most the mean of
the first ten. The comparison does not require the benchmark bound `[0, 1]`. -/
theorem top100Mean_le_top10Mean {s : Fin 100 → ℝ} (hs : Antitone s) :
    top100Mean s ≤ top10Mean s := by
  have h := topKMean_antitone (hs.comp_monotone Fin.clamp_monotone)
    (k₁ := 10) (k₂ := 100) (by decide) (by decide)
  change topKMean (fun n => s (Fin.clamp n 99)) 100 ≤ topKMean (fun n => s (Fin.clamp n 99)) 10 at h
  rw [topKMean_clamp s (le_refl 100), topKMean_clamp s (by decide : 10 ≤ 100)] at h
  exact h

private theorem top10Mean_mono {s t : Fin 100 → ℝ} (h : ∀ i, s i ≤ t i) :
    top10Mean s ≤ top10Mean t := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => h (i.castLE (by decide))

private theorem top100Mean_mono {s t : Fin 100 → ℝ} (h : ∀ i, s i ≤ t i) :
    top100Mean s ≤ top100Mean t := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => h i

private theorem top10Mean_const (c : ℝ) : top10Mean (fun _ => c) = c := by
  simp [top10Mean]

private theorem top100Mean_const (c : ℝ) : top100Mean (fun _ => c) = c := by
  simp [top100Mean]

/-- For an antitone real vector of length one hundred, the mean of the first ten is at most
`s 0`, the first score. No benchmark bound `s i ∈ [0, 1]` is needed. -/
theorem top10Mean_le_first {s : Fin 100 → ℝ} (hs : Antitone s) : top10Mean s ≤ s 0 := by
  exact (top10Mean_mono (t := fun _ => s 0) fun i => hs (Fin.zero_le i)).trans_eq
    (top10Mean_const _)

/-- If `s i ≤ t i` for every index in `Fin 100`, the aggregate of `s` is at most that of `t`.
Both vectors may be arbitrary real scores: neither ranking nor `[0, 1]` bounds are needed. -/
theorem guacaMolTopKScore_mono {s t : Fin 100 → ℝ} (h : ∀ i, s i ≤ t i) :
    guacaMolTopKScore s ≤ guacaMolTopKScore t := by
  unfold guacaMolTopKScore
  linarith only [h 0, top10Mean_mono h, top100Mean_mono h]

/-- A constant vector of one hundred scores `c` has aggregate `c`, for any real `c`, even
outside the benchmark range `[0, 1]`. -/
theorem guacaMolTopKScore_const (c : ℝ) : guacaMolTopKScore (fun _ => c) = c := by
  rw [guacaMolTopKScore, top10Mean_const, top100Mean_const]
  linarith

/-- If each of the hundred real scores lies in the benchmark interval `[0, 1]`, then so do
`s 0`, `top10Mean s` and `top100Mean s`. No ranking assumption is needed. -/
theorem prefixMeans_mem_Icc {s : Fin 100 → ℝ} (hs : ∀ i, s i ∈ Set.Icc 0 1) :
    s 0 ∈ Set.Icc 0 1 ∧ top10Mean s ∈ Set.Icc 0 1 ∧ top100Mean s ∈ Set.Icc 0 1 := by
  have hlo : ∀ i, (fun _ => (0 : ℝ)) i ≤ s i := fun i => (hs i).1
  have hhi : ∀ i, s i ≤ (fun _ => (1 : ℝ)) i := fun i => (hs i).2
  refine ⟨hs 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [top10Mean_const] using top10Mean_mono hlo
  · simpa only [top10Mean_const] using top10Mean_mono hhi
  · simpa only [top100Mean_const] using top100Mean_mono hlo
  · simpa only [top100Mean_const] using top100Mean_mono hhi

/-- If each of the hundred real scores belongs to the benchmark interval `[0, 1]`, their
GuacaMol aggregate belongs to `[0, 1]`, whether or not the vector is antitone. -/
theorem guacaMolTopKScore_mem_Icc {s : Fin 100 → ℝ} (hs : ∀ i, s i ∈ Set.Icc 0 1) :
    guacaMolTopKScore s ∈ Set.Icc 0 1 := by
  obtain ⟨h₁, h₁₀, h₁₀₀⟩ := prefixMeans_mem_Icc hs
  unfold guacaMolTopKScore
  exact ⟨by linarith only [h₁.1, h₁₀.1, h₁₀₀.1], by linarith only [h₁.2, h₁₀.2, h₁₀₀.2]⟩

/-- For any antitone vector of one hundred real scores, the aggregate is between the full
mean `top100Mean s` and the best score `s 0`, even without the benchmark range `[0, 1]`. -/
theorem guacaMolTopKScore_mem_Icc_of_antitone {s : Fin 100 → ℝ} (hs : Antitone s) :
    guacaMolTopKScore s ∈ Set.Icc (top100Mean s) (s 0) := by
  have h := top100Mean_le_top10Mean hs
  have h' := top10Mean_le_first hs
  unfold guacaMolTopKScore
  exact ⟨by linarith, by linarith⟩

private theorem eq_of_score_eq {s t : Fin 100 → ℝ} (hle : ∀ i, s i ≤ t i)
    (heq : guacaMolTopKScore s = guacaMolTopKScore t) : s = t := by
  unfold guacaMolTopKScore at heq
  have hall : top100Mean s = top100Mean t := le_antisymm (top100Mean_mono hle)
    (by linarith only [heq, hle 0, top10Mean_mono hle])
  unfold top100Mean at hall
  have hsum : ∑ i, s i = ∑ i, t i := by linarith only [hall]
  funext i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)

/-- If all hundred real scores are at most one, the aggregate is one exactly when every score
is one. In particular this holds on `[0, 1]`; neither nonnegativity nor ranking is needed. -/
theorem guacaMolTopKScore_eq_one_iff {s : Fin 100 → ℝ} (hs : ∀ i, s i ≤ 1) :
    guacaMolTopKScore s = 1 ↔ ∀ i, s i = 1 := by
  constructor
  · intro h
    exact congrFun (eq_of_score_eq (t := fun _ => 1) hs (h.trans (guacaMolTopKScore_const 1).symm))
  · intro h
    rw [funext h, guacaMolTopKScore_const]

/-- If all hundred real scores are nonnegative, the aggregate is zero exactly when every score
is zero. In particular this holds on `[0, 1]`; neither an upper bound nor ranking is needed. -/
theorem guacaMolTopKScore_eq_zero_iff {s : Fin 100 → ℝ} (hs : ∀ i, 0 ≤ s i) :
    guacaMolTopKScore s = 0 ↔ ∀ i, s i = 0 := by
  constructor
  · intro h
    have heq := eq_of_score_eq (s := fun _ => 0) hs ((guacaMolTopKScore_const 0).trans h.symm)
    exact congrFun heq.symm
  · intro h
    rw [funext h, guacaMolTopKScore_const]

/-- If the first of a hundred real scores equals one and every other score is zero, the
benchmark aggregate is `(1 + 1/10 + 1/100)/3 = 37/100`. These hypotheses already force
ranking and the benchmark range `[0, 1]`. -/
theorem guacaMolTopKScore_single_hit {s : Fin 100 → ℝ} (h₀ : s 0 = 1)
    (hrest : ∀ i ≠ 0, s i = 0) : guacaMolTopKScore s = 37 / 100 := by
  have h₁₀ : (∑ i : Fin 10, s (i.castLE (by decide))) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · exact h₀
    · intro i _ hi
      exact hrest _ (fun e => hi (Fin.ext (congrArg (Fin.val (n := 100)) e)))
  have h₁₀₀ : (∑ i, s i) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun i _ hi => hrest i hi), h₀]
  rw [guacaMolTopKScore, top10Mean, top100Mean, h₀, h₁₀, h₁₀₀]
  norm_num

end Domains.Chemistry.Cheminformatics.TopKAggregatedScore
