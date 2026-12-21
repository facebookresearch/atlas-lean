/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomization
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Consistency of the weighted median MR estimator under a valid-weight margin

If the limiting weight of the valid instruments exceeds `(1 + max_j w_j^∞) / 2`, the interpolated
weighted median Mendelian randomization estimator converges in probability to the causal effect,
whatever the estimates of the invalid variants do.

## Main results

* `tendstoInMeasure_weightedMedianMREstimator`: the consistency under the valid-weight margin.

## Implementation notes

* The theorem keeps the name, the statement and the docstring it had as a wanted statement.
* The proof is derived here. With positive weights the midpoint percentiles increase, so the
  interpolant at `t` lies above every ordered estimate whose percentile is at most `t` and below
  every one whose percentile is at least `t`. When the valid weight is at least `(1 + w_k) / 2`
  for every `k`, the first valid estimate in the order has percentile at most `1/2` (only invalid
  weight precedes it) and the last one has percentile at least `1/2`, so the estimator lies
  between two valid ratio estimates. The weights converge in probability, so this finite-sample
  margin holds outside events of vanishing probability, and a union bound finishes the proof.
* The source's claim of consistency when at least half of the weight comes from valid variants
  fails for the interpolated estimator, even when no single variant carries more than half of the
  weight, as the source assumes: two valid variants with estimate `0` and weights `1/4` and `3/10`
  and an invalid one with estimate `1` and weight `9/20` give the value `4/15` or `3/14`, as the
  order of the tied valid estimates puts one or the other first, as the tests check. Two variants
  with weights `3/5` (valid, estimate `0`) and `2/5` (estimate `1`) give the value `2/5`.
* The proof uses neither the nonzero-exposure hypothesis nor the nonnegativity and normalization
  of the limiting weights; the statement keeps them.

## References

* J. Bowden, G. Davey Smith, P. C. Haycock and S. Burgess, *Consistent Estimation in Mendelian
  Randomization with Some Invalid Instruments Using a Weighted Median Estimator*, Genetic
  Epidemiology 40 (2016), 304–314, doi:10.1002/gepi.21965, PMC4849733: Methods, "Weighted Median
  Estimator" (the percentiles `100 (s_j - w_j / 2)`, the interpolation, and the claim of
  consistency "if at least 50% of the weight comes from valid IVs").
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.WeightedMedianMRConsistencyWanted

open MeasureTheory Filter
open scoped BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted
  (weightedMedianMREstimator weightedMedianInterpolant midpointPercentile cumulativeWeight)

/-! ### The interpolant between its knots -/

section Interpolant

variable {n : ℕ}

private theorem cumulativeWeight_succ (v : Fin (n + 1) → ℝ) (j : Fin n) :
    cumulativeWeight v j.succ = cumulativeWeight v j.castSucc + v j.succ := by
  unfold cumulativeWeight
  have h : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have hnot : j.succ ∉ Finset.Iic j.castSucc := by
    simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [h, Finset.sum_insert hnot]
  ring

private theorem midpointPercentile_succ_sub (v : Fin (n + 1) → ℝ) (j : Fin n) :
    midpointPercentile v j.succ - midpointPercentile v j.castSucc =
      v j.castSucc / 2 + v j.succ / 2 := by
  unfold midpointPercentile
  rw [cumulativeWeight_succ]
  ring

private theorem midpointPercentile_lt_succ {v : Fin (n + 1) → ℝ} (hv : ∀ j, 0 < v j)
    (j : Fin n) : midpointPercentile v j.castSucc < midpointPercentile v j.succ := by
  have h := midpointPercentile_succ_sub v j
  have h1 := hv j.castSucc
  have h2 := hv j.succ
  linarith

private theorem monotone_midpointPercentile {v : Fin (n + 1) → ℝ} (hv : ∀ j, 0 < v j) :
    Monotone (midpointPercentile v) :=
  Fin.monotone_iff_le_succ.2 fun j => (midpointPercentile_lt_succ hv j).le

private theorem coeff_nonneg {a b t : ℝ} (hab : a < b) :
    0 ≤ min (max (t - a) 0) (b - a) / (b - a) :=
  div_nonneg (le_min (le_max_right _ _) (by linarith)) (by linarith)

private theorem coeff_le_one {a b t : ℝ} (hab : a < b) :
    min (max (t - a) 0) (b - a) / (b - a) ≤ 1 := by
  rw [div_le_one (by linarith)]
  exact min_le_right _ _

private theorem coeff_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    min (max (t - a) 0) (b - a) / (b - a) = 0 := by
  rw [max_eq_right (by linarith), min_eq_left (by linarith), zero_div]

private theorem coeff_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    min (max (t - a) 0) (b - a) / (b - a) = 1 := by
  rw [max_eq_left (by linarith), min_eq_right (by linarith), div_self (by linarith)]

-- The increments up to the knot `m` telescope to `x m - x 0`.
private theorem sum_ite_succ_le (x : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    ∑ j : Fin n, (if j.succ ≤ m then x j.succ - x j.castSucc else 0) = x m - x 0 := by
  induction m using Fin.induction with
  | zero =>
    rw [sub_self]
    refine Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => ?_
    simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at h
    omega
  | succ i ih =>
    have hsplit : ∀ j : Fin n, (if j.succ ≤ i.succ then x j.succ - x j.castSucc else 0) =
        (if j.succ ≤ i.castSucc then x j.succ - x j.castSucc else 0) +
          (if j = i then x j.succ - x j.castSucc else 0) := by
      intro j
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring

-- With increasing data and positive weights, the interpolant at `t` is at least every ordered
-- estimate whose percentile is at most `t`.
private theorem le_interpolant {x v : Fin (n + 1) → ℝ} (hx : Monotone x) (hv : ∀ j, 0 < v j)
    {m : Fin (n + 1)} {t : ℝ} (ht : midpointPercentile v m ≤ t) :
    x m ≤ weightedMedianInterpolant x v t := by
  have hmono := monotone_midpointPercentile hv
  have key : 0 ≤ ∑ j : Fin n, ((x j.succ - x j.castSucc) *
      (min (max (t - midpointPercentile v j.castSucc) 0)
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc) /
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc)) -
      (if j.succ ≤ m then x j.succ - x j.castSucc else 0)) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hgap := midpointPercentile_lt_succ hv j
    have hdx : 0 ≤ x j.succ - x j.castSucc := by
      refine sub_nonneg.2 (hx ?_)
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    split_ifs with h
    · rw [coeff_eq_one hgap ((hmono h).trans ht), mul_one, sub_self]
    · rw [sub_zero]
      exact mul_nonneg hdx (coeff_nonneg hgap)
  rw [Finset.sum_sub_distrib, sum_ite_succ_le] at key
  unfold weightedMedianInterpolant
  linarith

-- The interpolant at `t` is at most every ordered estimate whose percentile is at least `t`.
private theorem interpolant_le {x v : Fin (n + 1) → ℝ} (hx : Monotone x) (hv : ∀ j, 0 < v j)
    {m : Fin (n + 1)} {t : ℝ} (ht : t ≤ midpointPercentile v m) :
    weightedMedianInterpolant x v t ≤ x m := by
  have hmono := monotone_midpointPercentile hv
  have key : ∑ j : Fin n, ((x j.succ - x j.castSucc) *
      (min (max (t - midpointPercentile v j.castSucc) 0)
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc) /
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc)) -
      (if j.succ ≤ m then x j.succ - x j.castSucc else 0)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    have hgap := midpointPercentile_lt_succ hv j
    have hdx : 0 ≤ x j.succ - x j.castSucc := by
      refine sub_nonneg.2 (hx ?_)
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    split_ifs with h
    · have h1 := mul_le_mul_of_nonneg_left (coeff_le_one (t := t) hgap) hdx
      linarith
    · have hm : m ≤ j.castSucc := by
        simp only [not_le, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
      rw [coeff_eq_zero hgap (ht.trans (hmono hm)), mul_zero, sub_zero]
  rw [Finset.sum_sub_distrib, sum_ite_succ_le] at key
  unfold weightedMedianInterpolant
  linarith

end Interpolant

/-! ### The first and last valid estimates bracket the median -/

section Bracket

variable {n : ℕ} {w : Fin (n + 1) → ℝ} {σ : Equiv.Perm (Fin (n + 1))}
  {Valid : Finset (Fin (n + 1))}

-- The weight on the valid positions of the ordering is the valid weight.
private theorem sum_filter_valid (w : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (Valid : Finset (Fin (n + 1))) :
    ∑ i ∈ Finset.univ.filter (fun i => σ i ∈ Valid), w (σ i) = ∑ j ∈ Valid, w j := by
  rw [Finset.sum_filter, Equiv.sum_comp σ (fun j => if j ∈ Valid then w j else 0),
    Finset.sum_ite_mem, Finset.univ_inter]

private theorem midpointPercentile_le_half (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1)
    (hmargin : ∀ k, (1 + w k) / 2 ≤ ∑ j ∈ Valid, w j)
    (hT : (Finset.univ.filter fun i => σ i ∈ Valid).Nonempty) :
    midpointPercentile (fun j => w (σ j))
      ((Finset.univ.filter fun i => σ i ∈ Valid).min' hT) ≤ 1 / 2 := by
  set T := Finset.univ.filter fun i => σ i ∈ Valid with hTdef
  set a := T.min' hT with ha
  have hσa : σ a ∈ Valid := (Finset.mem_filter.1 (Finset.min'_mem T hT)).2
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => σ i ∈ Valid)
    (fun i => w (σ i))
  rw [sum_filter_valid, Equiv.sum_comp σ w, hsum] at hsplit
  -- only invalid positions precede the first valid one
  have hsub : Finset.Iio a ⊆ Finset.univ.filter fun i => ¬ σ i ∈ Valid := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hkV
    have hak : a ≤ k := Finset.min'_le T k (by simp [hTdef, hkV])
    exact absurd (Finset.mem_Iio.1 hk) (not_lt.2 hak)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => (hw (σ k)).le : ∀ k ∈ Finset.univ.filter (fun i => ¬ σ i ∈ Valid),
      k ∉ Finset.Iio a → 0 ≤ w (σ k))
  have hIic : cumulativeWeight (fun j => w (σ j)) a = ∑ k ∈ Finset.Iio a, w (σ k) + w (σ a) := by
    unfold cumulativeWeight
    rw [Finset.Iic_eq_cons_Iio, Finset.sum_cons]
    ring
  unfold midpointPercentile
  rw [hIic]
  have hm := hmargin (σ a)
  linarith

private theorem half_le_midpointPercentile (hw : ∀ j, 0 < w j)
    (hmargin : ∀ k, (1 + w k) / 2 ≤ ∑ j ∈ Valid, w j)
    (hT : (Finset.univ.filter fun i => σ i ∈ Valid).Nonempty) :
    1 / 2 ≤ midpointPercentile (fun j => w (σ j))
      ((Finset.univ.filter fun i => σ i ∈ Valid).max' hT) := by
  set T := Finset.univ.filter fun i => σ i ∈ Valid with hTdef
  set b := T.max' hT with hb
  have hσb : σ b ∈ Valid := (Finset.mem_filter.1 (Finset.max'_mem T hT)).2
  -- every valid position is at most the last one
  have hsub : T ⊆ Finset.Iic b := fun k hk => Finset.mem_Iic.2 (Finset.le_max' T k hk)
  have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => (hw (σ k)).le : ∀ k ∈ Finset.Iic b, k ∉ T → 0 ≤ w (σ k))
  rw [hTdef, sum_filter_valid] at hge
  unfold midpointPercentile cumulativeWeight
  have hm := hmargin (σ b)
  linarith

-- The estimator lies between the first and the last valid ratio estimate.
private theorem abs_weightedMedianMREstimator_sub_lt {bX bY : Fin (n + 1) → ℝ} {β ε : ℝ}
    (horder : Monotone fun j => ratioEstimate bX bY (σ j)) (hw : ∀ j, 0 < w j)
    (hsum : ∑ j, w j = 1) (hmargin : ∀ k, (1 + w k) / 2 ≤ ∑ j ∈ Valid, w j)
    (hβ : ∀ j ∈ Valid, |ratioEstimate bX bY j - β| < ε) :
    |weightedMedianMREstimator bX bY w σ - β| < ε := by
  have hpos : 0 < ∑ j ∈ Valid, w j := by
    have h1 := hmargin 0
    have h2 := hw 0
    linarith
  obtain ⟨j, hj⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
  have hT : (Finset.univ.filter fun i => σ i ∈ Valid).Nonempty :=
    ⟨σ.symm j, by simp [hj]⟩
  have hv : ∀ j, 0 < (fun j => w (σ j)) j := fun j => hw (σ j)
  have hlo := le_interpolant horder hv (midpointPercentile_le_half hw hsum hmargin hT)
  have hhi := interpolant_le horder hv (half_le_midpointPercentile hw hmargin hT)
  have ha := hβ _ (Finset.mem_filter.1 (Finset.min'_mem _ hT)).2
  have hb := hβ _ (Finset.mem_filter.1 (Finset.max'_mem _ hT)).2
  unfold weightedMedianMREstimator
  rw [abs_sub_lt_iff] at ha hb ⊢
  constructor <;> linarith

end Bracket

/-! ### Consistency -/

-- The statement keeps the hypotheses `hXne`, `hwInf_nonneg` and `hwInf_sum` of the wanted
-- statement; the proof does not use them (see the implementation notes).
set_option linter.unusedVariables false in
/-- **Consistency of the interpolated weighted median MR estimator under a valid-weight margin.**
With `J = n + 1 ≥ 1` variants fixed and sample size `N → ∞`, let `β̂_j` be the ratio estimate of
variant `j` and `w_j > 0` its normalized weight (`∑ j, w_j = 1`), all depending on `N`, and let
`β̂_WM` be the interpolated weighted median estimator computed from them with the ordering
permutation `σ`. Suppose the weights converge in probability to nonnegative constants `w_j^∞`
summing to `1`, and the ratio estimates of the valid instruments `V` converge in probability to the
true causal effect `β`, while the estimates of the variants outside `V` are arbitrary. If the valid
instruments carry a limiting weight `∑ j ∈ V, w_j^∞ > (1 + max_j w_j^∞) / 2`, witnessed here by a
maximizer `jmax`, then `β̂_WM` converges in probability to `β`. The almost-sure positivity,
normalization and nonzero-exposure hypotheses follow the estimator specification and the simple
median consistency statement.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator", Genetic
Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965 (PMC4849733), Supporting
Information Appendix 1. The source does not state the margin above in this general form. -/
theorem tendstoInMeasure_weightedMedianMREstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ}
    (Valid : Finset (Fin (n + 1)))
    (β : ℝ)
    (bX bY : ℕ → Fin (n + 1) → Ω → ℝ)
    (w : ℕ → Fin (n + 1) → Ω → ℝ)
    (σ : ℕ → Ω → Equiv.Perm (Fin (n + 1)))
    (wInf : Fin (n + 1) → ℝ)
    (hXne : ∀ (N : ℕ) (j : Fin (n + 1)), ∀ᵐ ω ∂μ, bX N j ω ≠ 0)
    (hwpos : ∀ (N : ℕ) (j : Fin (n + 1)), ∀ᵐ ω ∂μ, 0 < w N j ω)
    (hwsum : ∀ (N : ℕ), ∀ᵐ ω ∂μ, ∑ j, w N j ω = 1)
    (horder : ∀ (N : ℕ) (ω : Ω),
      Monotone (fun j => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) (σ N ω j)))
    (hwInf_nonneg : ∀ j, 0 ≤ wInf j)
    (hwInf_sum : ∑ j, wInf j = 1)
    (hwConv : ∀ j, TendstoInMeasure μ (fun N ω => w N j ω) atTop (fun _ => wInf j))
    (hValidConv : ∀ j ∈ Valid, TendstoInMeasure μ
      (fun N ω => ratioEstimate (fun k => bX N k ω) (fun k => bY N k ω) j) atTop
      (fun _ => β))
    (jmax : Fin (n + 1))
    (hjmax : ∀ j, wInf j ≤ wInf jmax)
    (hmargin : (1 + wInf jmax) / 2 < ∑ j ∈ Valid, wInf j) :
    TendstoInMeasure μ
      (fun N ω => weightedMedianMREstimator (fun k => bX N k ω) (fun k => bY N k ω)
        (fun k => w N k ω) (σ N ω))
      atTop (fun _ => β) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set δ := ∑ j ∈ Valid, wInf j - (1 + wInf jmax) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  set η : ℝ := δ / ((n : ℝ) + 2) with hη
  have hη0 : 0 < η := by positivity
  have hηδ : ((n : ℝ) + 2) * η = δ := by
    rw [hη]
    field_simp
  have hcard : (Valid.card : ℝ) ≤ n + 1 := by
    have h := Finset.card_le_univ Valid
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hcardη := mul_le_mul_of_nonneg_right hcard hη0.le
  -- The weights are positive and sum to one outside a null set.
  have hnull : ∀ N, μ {ω | ¬ ((∀ j, 0 < w N j ω) ∧ ∑ j, w N j ω = 1)} = 0 := fun N =>
    ae_iff.1 ((ae_all_iff.2 (hwpos N)).and (hwsum N))
  -- Outside the null set, the bad events of the weights and of the valid estimates, the
  -- estimator is within `ε` of `β`.
  have hsub : ∀ N, {ω | ε ≤ dist (weightedMedianMREstimator (fun k => bX N k ω)
      (fun k => bY N k ω) (fun k => w N k ω) (σ N ω)) β} ⊆
      {ω | ¬ ((∀ j, 0 < w N j ω) ∧ ∑ j, w N j ω = 1)} ∪
        ((⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), {ω | η ≤ dist (w N k ω) (wInf k)}) ∪
          ⋃ j ∈ Valid, {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω)
            (fun k => bY N k ω) j) β}) := by
    intro N ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_not, not_exists,
      not_le, Finset.mem_univ, exists_prop, true_and] at hnot
    obtain ⟨⟨hposω, hsumω⟩, hwclose, hβclose⟩ := hnot
    have hlow : ∑ j ∈ Valid, wInf j - Valid.card * η ≤ ∑ j ∈ Valid, w N j ω := by
      have h : ∑ j ∈ Valid, (wInf j - η) ≤ ∑ j ∈ Valid, w N j ω :=
        Finset.sum_le_sum fun j _ => by
          have hj := hwclose j
          rw [Real.dist_eq, abs_sub_lt_iff] at hj
          linarith
      rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    have hmarg : ∀ k, (1 + w N k ω) / 2 ≤ ∑ j ∈ Valid, w N j ω := by
      intro k
      have hk := hwclose k
      rw [Real.dist_eq, abs_sub_lt_iff] at hk
      have hjk := hjmax k
      linarith
    have h := abs_weightedMedianMREstimator_sub_lt (horder N ω) hposω hsumω hmarg
      (fun j hj => by
        rw [← Real.dist_eq]
        exact lt_of_not_ge fun h => hβclose j ⟨hj, h⟩)
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hω
    linarith
  have hlim : Tendsto (fun N => ∑ k, μ {ω | η ≤ dist (w N k ω) (wInf k)} +
      ∑ j ∈ Valid, μ {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω)
        (fun k => bY N k ω) j) β}) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => ∑ k, μ {ω | η ≤ dist (w N k ω) (wInf k)}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ =>
        tendstoInMeasure_iff_dist.1 (hwConv k) η hη0
    have h2 : Tendsto (fun N => ∑ j ∈ Valid, μ {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω)
        (fun k => bY N k ω) j) β}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Valid fun j hj =>
        tendstoInMeasure_iff_dist.1 (hValidConv j hj) ε hε
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun N => ?_
  calc _ ≤ _ := measure_mono (hsub N)
    _ ≤ _ := measure_union_le _ _
    _ ≤ 0 + (μ (⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))),
          {ω | η ≤ dist (w N k ω) (wInf k)}) +
        μ (⋃ j ∈ Valid, {ω | ε ≤ dist (ratioEstimate (fun k => bX N k ω)
          (fun k => bY N k ω) j) β})) := by
      rw [hnull N]
      gcongr
      exact measure_union_le _ _
    _ ≤ _ := by
      rw [zero_add]
      exact add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)

end WantedExt.Biology.StatisticalGenetics.WeightedMedianMRConsistencyWanted
