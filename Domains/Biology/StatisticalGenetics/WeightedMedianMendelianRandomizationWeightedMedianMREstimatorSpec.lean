/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomization
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Domains.Biology.StatisticalGenetics.SimpleMedianMendelianRandomization
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoint percentiles and weighted median interpolation

This module states and proves `weightedMedianMREstimator_spec`, which establishes endpoint bounds
and strictly increasing midpoint percentiles for positive normalized weights, continuity and
interpolation of the ordered ratios, the affine formula between adjacent knots, and recovery of
the simple median with uniform weights.

## Main results

* `weightedMedianMREstimator_spec`

## References

J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec
open WantedExt.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWanted

open scoped BigOperators
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (ratioEstimate)
open WantedExt.Biology.StatisticalGenetics.SimpleMedianMendelianRandomizationWanted
  (simpleMedian simpleMedianMREstimator)

private theorem percentile_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    midpointPercentile v 0 = v 0 / 2 := by
  have h : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext k
    simp
  simp only [midpointPercentile, cumulativeWeight, h, Finset.sum_singleton]
  ring

private theorem percentile_last {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∑ j, v j = 1) :
    midpointPercentile v (Fin.last n) = 1 - v (Fin.last n) / 2 := by
  have h : Finset.Iic (Fin.last n) = Finset.univ := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    exact Fin.le_last k
  simp only [midpointPercentile, cumulativeWeight, h, hv]

private theorem percentile_gap {n : ℕ} (v : Fin (n + 1) → ℝ) (j : Fin n) :
    midpointPercentile v j.succ - midpointPercentile v j.castSucc =
      (v j.castSucc + v j.succ) / 2 := by
  have h : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnot : j.succ ∉ Finset.Iic j.castSucc := by simp
  simp only [midpointPercentile, cumulativeWeight, h, Finset.sum_insert hnot]
  ring

private theorem percentile_strictMono {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∀ j, 0 < v j) : StrictMono (midpointPercentile v) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  have h := percentile_gap v j
  have h1 := hv j.castSucc
  have h2 := hv j.succ
  linarith

private theorem interpolant_continuous {n : ℕ} (x v : Fin (n + 1) → ℝ) :
    Continuous (weightedMedianInterpolant x v) := by
  unfold weightedMedianInterpolant
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact continuous_const.mul (((continuous_id.sub continuous_const).max
    continuous_const).min continuous_const |>.div_const _)

private theorem ramp_zero (a b t : ℝ) (hab : a < b) (ht : t ≤ a) :
    min (max (t - a) 0) (b - a) / (b - a) = 0 := by
  rw [max_eq_right (by linarith), min_eq_left (by linarith), zero_div]

private theorem ramp_one (a b t : ℝ) (hab : a < b) (ht : b ≤ t) :
    min (max (t - a) 0) (b - a) / (b - a) = 1 := by
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  exact div_self (by linarith)

private theorem ramp_between (a b t : ℝ) (ht : t ∈ Set.Icc a b) :
    min (max (t - a) 0) (b - a) / (b - a) = (t - a) / (b - a) := by
  rw [max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2])]

private theorem telescope_before {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    ∑ k ∈ Finset.Iio j, (x k.succ - x k.castSucc) = x j.castSucc - x 0 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) j
    · have hz : Finset.Iio (0 : Fin (n + 1)) = ∅ := by
        ext k
        simp
      simp [hz]
    · have h : Finset.Iio i.succ = Finset.Iic i.castSucc := by
        ext k
        simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def,
          Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [h, Fin.sum_Iic_sub]
      rfl

private theorem interpolant_between {n : ℕ} (x v : Fin (n + 1) → ℝ)
    (hp : StrictMono (midpointPercentile v)) (j : Fin n) (t : ℝ)
    (ht : t ∈ Set.Icc (midpointPercentile v j.castSucc) (midpointPercentile v j.succ)) :
    weightedMedianInterpolant x v t = x j.castSucc +
      (t - midpointPercentile v j.castSucc) /
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc) *
          (x j.succ - x j.castSucc) := by
  let p := midpointPercentile v
  let d := fun k : Fin n => x k.succ - x k.castSucc
  have hgap (k : Fin n) : p k.castSucc < p k.succ := hp (by simp)
  have hterm (k : Fin n) :
      d k * (min (max (t - p k.castSucc) 0) (p k.succ - p k.castSucc) /
        (p k.succ - p k.castSucc)) =
      (if k < j then d k else 0) +
        (if k = j then d j * ((t - p j.castSucc) / (p j.succ - p j.castSucc)) else 0) := by
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · have hk : k.succ ≤ j.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact hlt
      rw [ramp_one _ _ _ (hgap k) ((hp.monotone hk).trans ht.1)]
      simp [hlt, ne_of_lt hlt]
    · rw [ramp_between _ _ _ ht]
      simp [p]
    · have hk : j.succ ≤ k.castSucc := by
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        exact hgt
      rw [ramp_zero _ _ _ (hgap k) (ht.2.trans (hp.monotone hk))]
      simp [not_lt_of_gt hgt, ne_of_gt hgt]
  have hfilter : (Finset.univ.filter fun k : Fin n => k < j) = Finset.Iio j := by
    ext k
    simp
  have hsum : (∑ k : Fin n, if k < j then d k else 0) = x j.castSucc - x 0 := by
    rw [← Finset.sum_filter, hfilter]
    exact telescope_before x j
  unfold weightedMedianInterpolant
  change x 0 + ∑ k, d k * (min (max (t - p k.castSucc) 0)
    (p k.succ - p k.castSucc) / (p k.succ - p k.castSucc)) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp [d]
  ring

private theorem interpolant_knots {n : ℕ} (x v : Fin (n + 1) → ℝ)
    (hp : StrictMono (midpointPercentile v)) (j : Fin (n + 1)) :
    weightedMedianInterpolant x v (midpointPercentile v j) = x j := by
  refine Fin.cases ?_ (fun k => ?_) j
  · unfold weightedMedianInterpolant
    have hz (k : Fin n) :
        min (max (midpointPercentile v 0 - midpointPercentile v k.castSucc) 0)
          (midpointPercentile v k.succ - midpointPercentile v k.castSucc) /
          (midpointPercentile v k.succ - midpointPercentile v k.castSucc) = 0 :=
      ramp_zero _ _ _ (hp (by simp)) (hp.monotone (Fin.zero_le _))
    simp_rw [hz]
    simp
  · have hgap : midpointPercentile v k.castSucc < midpointPercentile v k.succ := hp (by simp)
    rw [interpolant_between x v hp k _ ⟨hgap.le, le_rfl⟩, div_self (ne_of_gt (sub_pos.2 hgap))]
    ring

private theorem percentile_uniform {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hv : ∀ j, v j = 1 / ((n + 1 : ℕ) : ℝ)) (j : Fin (n + 1)) :
    midpointPercentile v j = ((j : ℕ) + 1 / 2 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  unfold midpointPercentile cumulativeWeight
  simp_rw [hv]
  rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
  push_cast
  ring

private theorem uniform_median {n : ℕ} (bX bY v : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1)))
    (horder : Monotone (fun j => ratioEstimate bX bY (σ j)))
    (hp : StrictMono (midpointPercentile v))
    (hv : ∀ j, v j = 1 / ((n + 1 : ℕ) : ℝ)) :
    weightedMedianInterpolant (fun j => ratioEstimate bX bY (σ j)) v (1 / 2) =
      simpleMedianMREstimator bX bY := by
  let x := fun j => ratioEstimate bX bY (σ j)
  have hsort : ∀ j, ratioEstimate bX bY (Tuple.sort (fun j => ratioEstimate bX bY j) j) = x j := by
    have h := (Tuple.comp_sort_eq_comp_iff_monotone
      (f := fun j => ratioEstimate bX bY j) (σ := σ)).2 horder
    intro j
    exact (congrFun h j).symm
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold simpleMedianMREstimator simpleMedian
  rw [dite_eq_right (by omega)]
  split_ifs with hodd
  · let j : Fin (n + 1) := ⟨(n + 1) / 2, by omega⟩
    have hnat : 2 * ((n + 1) / 2) + 1 = n + 1 := by
      have h := Nat.odd_iff.1 hodd
      omega
    have hreal : 2 * (((n + 1) / 2 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hj : midpointPercentile v j = 1 / 2 := by
      rw [percentile_uniform v hv]
      apply (div_eq_iff (ne_of_gt hN)).2
      dsimp [j]
      linarith
    simp only [hsort]
    change weightedMedianInterpolant x v (1 / 2) = x j
    rw [← hj]
    exact interpolant_knots x v hp j
  · have heven : (n + 1) % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hodd)
    have hnat : 2 * ((n + 1) / 2) = n + 1 := by omega
    have hk : 1 ≤ (n + 1) / 2 := by omega
    let j : Fin n := ⟨(n + 1) / 2 - 1, by omega⟩
    have hreal : 2 * (((n + 1) / 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hjreal : ((j : ℕ) : ℝ) = (((n + 1) / 2 : ℕ) : ℝ) - 1 := by
      dsimp [j]
      rw [Nat.cast_sub hk, Nat.cast_one]
    have hlo : midpointPercentile v j.castSucc =
        (1 / 2 : ℝ) - 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [percentile_uniform v hv]
      simp only [Fin.val_castSucc]
      rw [hjreal]
      field_simp
      norm_num only [Nat.cast_add, Nat.cast_one] at hreal ⊢
      linarith
    have hhi : midpointPercentile v j.succ =
        (1 / 2 : ℝ) + 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [percentile_uniform v hv]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [hjreal]
      field_simp
      norm_num only [Nat.cast_add, Nat.cast_one] at hreal ⊢
      linarith
    have hpos : (0 : ℝ) < 1 / (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (midpointPercentile v j.castSucc)
        (midpointPercentile v j.succ) := by
      rw [hlo, hhi]
      constructor <;> linarith
    have hfrac : ((1 / 2 : ℝ) - midpointPercentile v j.castSucc) /
        (midpointPercentile v j.succ - midpointPercentile v j.castSucc) = 1 / 2 := by
      rw [hlo, hhi]
      apply (div_eq_iff (by linarith :
        (1 / 2 + 1 / (2 * ((n + 1 : ℕ) : ℝ))) -
          (1 / 2 - 1 / (2 * ((n + 1 : ℕ) : ℝ))) ≠ 0)).2
      ring
    simp only [hsort]
    have hjhi : j.succ = (⟨(n + 1) / 2, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      dsimp [j]
      omega
    change weightedMedianInterpolant x v (1 / 2) =
      (x j.castSucc + x ⟨(n + 1) / 2, by omega⟩) / 2
    rw [← hjhi, interpolant_between x v hp j _ ht, hfrac]
    ring

/-- **Midpoint percentiles and interpolant of the weighted median Mendelian randomization
estimator.** For `J = n + 1 ≥ 1` variants, let `σ` be a fixed ordering of their ratio
estimates, allowing any fixed order among ties. With positive normalized weights, the midpoint
percentiles bracket `1/2` and are strictly increasing. The interpolant is continuous on the
interval between the endpoint percentiles, passes through each ordered ratio estimate, and is
linear on every adjacent-knot interval. The weighted median estimator is its value at `1/2`;
equal weights recover the simple median MR estimator, including both odd and even numbers of
variants.

The nonzero exposure hypothesis ensures genuine ratios rather than the value 0 that a zero
denominator gives. Weights are otherwise arbitrary; `normalizedIVWWeight bX se` is the choice
Bowden et al. suggest when the outcome standard errors are positive. The case `n = 0` has a
singleton interpolation interval and the estimator is the sole ratio estimate.

Source: J. Bowden, G. Davey Smith, P. C. Haycock, and S. Burgess, "Consistent Estimation in
Mendelian Randomization with Some Invalid Instruments Using a Weighted Median Estimator",
Genetic Epidemiology 40 (2016), 304–314, https://doi.org/10.1002/gepi.21965. -/
public theorem weightedMedianMREstimator_spec
    {n : ℕ} (bX bY w : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (hXne : ∀ j, bX j ≠ 0)
    (horder : Monotone (fun j => ratioEstimate bX bY (σ j)))
    (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    let x := fun j => ratioEstimate bX bY (σ j)
    let v := fun j => w (σ j)
    let p := midpointPercentile v
    let F := weightedMedianInterpolant x v
    p 0 = v 0 / 2 ∧ p 0 ≤ 1 / 2 ∧
    p (Fin.last n) = 1 - v (Fin.last n) / 2 ∧ 1 / 2 ≤ p (Fin.last n) ∧
    StrictMono p ∧
    ContinuousOn F (Set.Icc (p 0) (p (Fin.last n))) ∧
    (∀ j, F (p j) = x j) ∧
    (∀ (j : Fin n) (t : ℝ), t ∈ Set.Icc (p j.castSucc) (p j.succ) →
      F t = x j.castSucc + (t - p j.castSucc) / (p j.succ - p j.castSucc) *
        (x j.succ - x j.castSucc)) ∧
    weightedMedianMREstimator bX bY w σ = F (1 / 2) ∧
    ((∀ j, w j = 1 / ((n + 1 : ℕ) : ℝ)) →
      weightedMedianMREstimator bX bY w σ = simpleMedianMREstimator bX bY)
    := by
  classical
  let x := fun j => ratioEstimate bX bY (σ j)
  let v := fun j => w (σ j)
  let p := midpointPercentile v
  let F := weightedMedianInterpolant x v
  have hv : ∀ j, 0 < v j := fun j => hw (σ j)
  have hvsum : ∑ j, v j = 1 := by
    rw [Equiv.sum_comp σ w]
    exact hsum
  have hvle (j : Fin (n + 1)) : v j ≤ 1 := by
    rw [← hvsum]
    exact Finset.single_le_sum (fun k _ => (hv k).le) (Finset.mem_univ j)
  have hp : StrictMono p := percentile_strictMono v hv
  have h0 : p 0 = v 0 / 2 := percentile_zero v
  have hlast : p (Fin.last n) = 1 - v (Fin.last n) / 2 := percentile_last v hvsum
  change p 0 = v 0 / 2 ∧ p 0 ≤ 1 / 2 ∧
    p (Fin.last n) = 1 - v (Fin.last n) / 2 ∧ 1 / 2 ≤ p (Fin.last n) ∧
    StrictMono p ∧ ContinuousOn F (Set.Icc (p 0) (p (Fin.last n))) ∧
    (∀ j, F (p j) = x j) ∧
    (∀ (j : Fin n) (t : ℝ), t ∈ Set.Icc (p j.castSucc) (p j.succ) →
      F t = x j.castSucc + (t - p j.castSucc) / (p j.succ - p j.castSucc) *
        (x j.succ - x j.castSucc)) ∧
    weightedMedianMREstimator bX bY w σ = F (1 / 2) ∧
    ((∀ j, w j = 1 / ((n + 1 : ℕ) : ℝ)) →
      weightedMedianMREstimator bX bY w σ = simpleMedianMREstimator bX bY)
  refine ⟨h0, ?_, hlast, ?_, hp, (interpolant_continuous x v).continuousOn,
    interpolant_knots x v hp, interpolant_between x v hp, rfl, ?_⟩
  · rw [h0]
    linarith [hvle 0]
  · rw [hlast]
    linarith [hvle (Fin.last n)]
  · intro hu
    exact uniform_median bX bY v σ horder hp (fun j => hu (σ j))

end Domains.Biology.StatisticalGenetics.WeightedMedianMendelianRandomizationWeightedMedianMREstimatorSpec
