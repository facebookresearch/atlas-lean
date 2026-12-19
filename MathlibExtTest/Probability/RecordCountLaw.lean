/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecordCountLaw
import all MathlibExt.Probability.RecordTimes
import all MathlibExt.Probability.Distributions.PoissonBinomialEventCount
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # The count of strict upper records in an actual Gaussian sample -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace MathlibExtTest.Probability.RecordCountLaw

private abbrev γ := gaussianReal 0 1
private abbrev P := Measure.infinitePi (fun _ : ℕ ↦ γ)
private abbrev X (k : ℕ) (ω : ℕ → ℝ) := ω k
private abbrev R (n : ℕ) (ω : ℕ → ℝ) := {i : Fin n | ω ∈ upperRecord X i.val}.ncard
private lemma law (i : ℕ) : MeasurePreserving (X i) P γ := measurePreserving_eval_infinitePi _ _
private lemma indep : iIndepFun X P :=
  iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
private lemma cdf_cont : Continuous (cdf γ) := continuous_cdf_gaussianReal 0 one_ne_zero
private lemma count_meas (n : ℕ) : Measurable (R n) := by
  classical
  change Measurable fun ω ↦ {i : Fin n | ω ∈ upperRecord X i.val}.ncard
  simp_rw [ncard_eq_sum_indicator (E := fun i : Fin n ↦ upperRecord X i.val)]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator
    (measurableSet_upperRecord (fun i ↦ (law i).measurable) k.val)

-- The first four observations have eleven orderings that set exactly two records.
example : P.real {ω | R 4 ω = 2} = 11 / 24 := by
  rw [(upperRecord_count_stirling_cycle_law law indep cdf_cont 4 2).1]
  norm_num [Nat.stirlingFirst, Nat.factorial]

-- Evaluating the generating polynomial at -1 gives exact parity balance at every n ≥ 2.
example (n : ℕ) (hn : 2 ≤ n) : P.real {ω | Even (R n ω)} = 1 / 2 := by
  classical
  let A := {ω | Even (R n ω)}
  have hA : MeasurableSet A := count_meas n (.of_discrete (s := {k : ℕ | Even k}))
  have h := upperRecord_count_pgf law indep cdf_cont n (-1)
  have hz : (∏ i ∈ range n, (1 + ((-1 : ℂ) - 1) / ((i : ℂ) + 1))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.2 (show 1 < n by omega)) (by norm_num)
  rw [hz] at h
  have he : (fun ω ↦ (-1 : ℂ) ^ R n ω) = fun ω ↦ A.indicator (fun _ ↦ (2 : ℂ)) ω - 1 := by
    funext ω; rw [neg_one_pow_eq_ite]; by_cases hw : Even (R n ω) <;> norm_num [A, hw]
  change (∫ ω, (-1 : ℂ) ^ R n ω ∂P) = 0 at h
  rw [he, integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA, integral_const, probReal_univ, one_smul, Complex.real_smul] at h
  have hr := congrArg Complex.re h; simp [Complex.mul_re] at hr; change P.real A = _; linarith

-- At its logarithmic center the unscaled count is below or at the cutoff with limiting
-- probability 1/2. This uses a continuity set of the limiting Gaussian, not an atom estimate.
example : Tendsto (fun n : ℕ ↦ P.real {ω | (R n ω : ℝ) ≤ Real.log n})
    atTop (𝓝 (1 / 2)) := by
  let Y (n : ℕ) (ω : ℕ → ℝ) :=
    ((R n ω : ℝ) - Real.log n) / Real.sqrt (Real.log n)
  have h : TendstoInDistribution Y atTop id (fun _ ↦ P) γ :=
    upperRecord_count_central_limit law indep cdf_cont
  have hbd : (γ.map id) (frontier (Set.Iic (0 : ℝ))) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [Measure.map_id, frontier_Iic]; exact measure_singleton 0
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hbd
  change Tendsto (fun n ↦ (P.map (Y n)) (Set.Iic 0)) atTop (𝓝 ((γ.map id) (Set.Iic 0))) at ht
  rw [Measure.map_id] at ht
  have hr := (ENNReal.tendsto_toReal (measure_ne_top γ _)).comp ht
  change Tendsto (fun n ↦ (P.map (Y n)).real (Set.Iic 0)) atTop (𝓝 (γ.real (Set.Iic 0))) at hr
  rw [← cdf_eq_real, cdf_gaussianReal_zero] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [measureReal_def,
    Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic]
  congr 2; ext ω
  change ((R n ω : ℝ) - Real.log n) / Real.sqrt (Real.log n) ≤ 0 ↔ _
  have hd : 0 < Real.sqrt (Real.log n) :=
    Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  simp only [div_le_iff₀ hd, zero_mul, sub_nonpos, Set.mem_ofPred_eq]

end MathlibExtTest.Probability.RecordCountLaw
