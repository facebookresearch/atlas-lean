/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleObservationSets
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-! # Fisher's equal- and unequal-size observation windows -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

/-- For positive sample sizes `n i` and immigration rate `θ > 0`, take successive windows
between the Fisher times `log (θ + cumulative sample size) - log θ`. Each family count is
Poisson with mean `θ log ((θ+n i)/θ)`. For `i ≠ j` their covariance is
`θ log ((θ+n i)(θ+n j)/(θ(θ+n i+n j)))`, independent of the intervening sample sizes.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §4.2, Theorem 2. -/
public theorem IsYuleImmigration.fisher_windows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P)
    (hθ : 0 < θ) (n : ℕ → ℕ) (hn : ∀ i, 0 < n i) :
    (∀ i, HasLaw (observableCount T E (fisherTime θ n i) (fisherTime θ n (i+1)))
      (poissonMeasure ((θ:ℝ) * log (((θ:ℝ)+n i)/θ)).toNNReal) P) ∧
    ∀ i j, i ≠ j → cov[fun ω ↦ (observableCount T E (fisherTime θ n i) (fisherTime θ n (i+1)) ω:ℝ),
      fun ω ↦ (observableCount T E (fisherTime θ n j) (fisherTime θ n (j+1)) ω:ℝ);P] =
        θ * log (((θ:ℝ)+n i)*(θ+n j)/(θ*(θ+n i+n j))) := by
  have hr := NNReal.coe_pos.mpr hθ
  have hmono : StrictMono (fisherTime θ n) := strictMono_nat_of_lt_succ
    (fun i ↦ fisherTime_lt_succ hr (hn i))
  have hnon (i : ℕ) : 0 ≤ fisherTime θ n i := by
    simpa using hmono.monotone (Nat.zero_le i)
  constructor
  · intro i
    have hh := h.hasLaw_observableCount_window hθ (hnon i) (hmono (Nat.lt_succ_self i))
    rw [exp_fisherTime_succ_sub hr] at hh
    have hrateEq : (n i : ℝ) / θ + 1 = ((θ : ℝ) + n i) / θ := by
      field_simp
      ring
    rwa [hrateEq] at hh
  · let X (i : ℕ) (ω : Ω) : ℝ := observableCount T E (fisherTime θ n i) (fisherTime θ n (i+1)) ω
    have ordered {i j : ℕ} (hij : i < j) : cov[X i,X j;P] =
        θ * log (((θ:ℝ)+n i)*(θ+n j)/(θ*(θ+n i+n j))) := by
      have hc := (h.two_windows hθ (hnon i) (hmono (Nat.lt_succ_self i))
        (hmono.monotone hij) (hmono (Nat.lt_succ_self j))).2.2.2.2.1
      rw [exp_fisherTime_succ_sub hr, exp_fisherTime_succ_sub hr] at hc
      rw [show cov[X i,X j;P] = _ from hc]
      congr 2
      have hsum : 0 < (θ:ℝ)+n i+n j := by positivity
      have hd : 0 < (n j:ℝ)/θ + n i/θ + 1 := by positivity
      field_simp
      ring
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact ordered hij
    · rw [covariance_comm]
      change cov[X j,X i;P] = _
      rw [ordered hij, mul_comm ((θ:ℝ)+n j), add_right_comm (θ:ℝ) (n j:ℝ)]

private lemma variance_pair_sum (p : ℕ) (hp : 2 ≤ p) (v : ℝ) :
    (∑ i ∈ Finset.range p, ∑ _j ∈ Finset.Ioo i p, 2*v) / ((p:ℝ)*(p-1)) = v := by
  have h0 : p ≠ 0 := by omega
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hrev : (∑ i ∈ Finset.range p, (p-i-1)) = ∑ i ∈ Finset.range p, i := by
    convert Finset.sum_range_reflect (fun i : ℕ ↦ i) p using 1
    apply Finset.sum_congr rfl
    intro i _
    omega
  have hc := Finset.sum_range_id_mul_two p
  rw [← hrev] at hc
  have hc' : (∑ i ∈ Finset.range p, ((p-i-1 : ℕ):ℝ))*2 = (p:ℝ)*(p-1) := by
    have he := congrArg (Nat.cast : ℕ → ℝ) hc
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one] using he
  simp only [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul, ← Finset.sum_mul]
  apply (div_eq_iff (mul_pos (Nat.cast_pos.mpr (by omega)) h1).ne').mpr
  linear_combination v * hc'

/-- For `p ≥ 2` equal-sized windows, the expected sample variance of the observed counts is
`θ log ((2m+θ)/(m+θ))` for each positive sample size `m`, and tends to `θ log 2` as `m → ∞`.
The sample variance is the sum of all unordered squared differences divided by `p(p−1)`.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §4.2, Corollary 3, and §4.3. -/
public theorem IsYuleImmigration.fisher_sample_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (p : ℕ) (hp : 2 ≤ p) :
    let V : ℕ → Ω → ℝ := fun m ω ↦ (∑ i ∈ Finset.range p, ∑ j ∈ Finset.Ioo i p,
      ((observableCount T E (fisherTime θ (fun _ ↦ m) i) (fisherTime θ (fun _ ↦ m) (i+1)) ω:ℝ) -
        observableCount T E (fisherTime θ (fun _ ↦ m) j) (fisherTime θ (fun _ ↦ m) (j+1)) ω)^2) /
          ((p:ℝ)*(p-1))
    (∀ m : ℕ, 0 < m → ∫ ω, V m ω ∂P = θ * log ((2*(m:ℝ)+θ)/(m+θ))) ∧
      Tendsto (fun m : ℕ ↦ ∫ ω, V m ω ∂P) atTop (𝓝 (θ*log 2)) := by
  let X (m i : ℕ) (ω : Ω) : ℕ := observableCount T E (fisherTime θ (fun _ ↦ m) i)
    (fisherTime θ (fun _ ↦ m) (i+1)) ω
  let V (m : ℕ) (ω : Ω) := (∑ i ∈ Finset.range p, ∑ j ∈ Finset.Ioo i p,
    ((X m i ω:ℝ)-X m j ω)^2) / ((p:ℝ)*(p-1))
  have := h.isProbabilityMeasure hθ
  have hr := NNReal.coe_pos.mpr hθ
  have val (m : ℕ) (hm : 0 < m) : ∫ ω, V m ω ∂P = θ * log ((2*(m:ℝ)+θ)/(m+θ)) := by
    let Y (i : ℕ) (ω : Ω) : ℝ := X m i ω
    let rate := (θ:ℝ) * log (((θ:ℝ)+m)/θ)
    let γ := (θ:ℝ) * log (((θ:ℝ)+m)*(θ+m)/(θ*(θ+m+m)))
    have hrate0 : 0 ≤ rate := mul_nonneg hr.le (log_nonneg ((one_le_div hr).mpr
      (le_add_of_nonneg_right (Nat.cast_nonneg m))))
    obtain ⟨hLaw,hCov⟩ := h.fisher_windows hθ (fun _ ↦ m) (fun _ ↦ hm)
    have hl (i : ℕ) : HasLaw (X m i) (poissonMeasure rate.toNNReal) P := hLaw i
    have hmem (i : ℕ) : MemLp (Y i) 2 P := (hl i).memLp_comp
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_natCast_sq_poissonMeasure _))
    have hmean (i : ℕ) : ∫ ω, Y i ω ∂P = rate :=
      ((hl i).integral_comp (f := fun n : ℕ ↦ (n:ℝ)) (by fun_prop)).trans
        ((integral_natCast_poissonMeasure _).trans (Real.coe_toNNReal _ hrate0))
    have hvar (i : ℕ) : Var[Y i;P] = rate := by
      have he := variance_map (X := fun n : ℕ ↦ (n:ℝ))
        (measurable_from_nat.aemeasurable) (hl i).aemeasurable
      rw [(hl i).map_eq] at he
      exact he.symm.trans ((variance_natCast_poissonMeasure _).trans (Real.coe_toNNReal _ hrate0))
    have hdiff (i j : ℕ) (hij : i ≠ j) :
        (∫ ω, (Y i ω-Y j ω)^2 ∂P) = 2*(rate-γ) := by
      have hv := variance_sub (hmem i) (hmem j)
      have he := variance_eq_sub ((hmem i).sub (hmem j))
      have hzero : (∫ ω, (Y i-Y j) ω ∂P) = 0 := by
        simp only [Pi.sub_apply, integral_sub ((hmem i).integrable (by simp))
          ((hmem j).integrable (by simp)), hmean, sub_self]
      rw [hzero, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
      rw [hvar, hvar, show cov[Y i,Y j;P] = γ from hCov i j hij] at hv
      change Var[Y i - Y j;P] = (∫ ω, (Y i ω - Y j ω)^2 ∂P) at he
      linarith
    have hi (i j : ℕ) : Integrable (fun ω ↦ (Y i ω - Y j ω)^2) P :=
      ((hmem i).sub (hmem j)).integrable_sq
    change (∫ ω, (∑ i ∈ Finset.range p, ∑ j ∈ Finset.Ioo i p, (Y i ω-Y j ω)^2) /
      ((p:ℝ)*(p-1)) ∂P) = _
    rw [integral_div, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j)]
    have hpair : (∑ i ∈ Finset.range p, ∑ j ∈ Finset.Ioo i p, ∫ ω, (Y i ω-Y j ω)^2 ∂P) =
        ∑ i ∈ Finset.range p, ∑ _j ∈ Finset.Ioo i p, 2*(rate-γ) := by
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j hj
      exact hdiff i j (Finset.mem_Ioo.mp hj).1.ne
    rw [hpair, variance_pair_sum p hp]
    change _ - _ = _
    dsimp only [rate, γ]
    rw [← mul_sub, ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp
    ring
  refine ⟨val, ?_⟩
  have hden : Tendsto (fun n : ℕ ↦ (n:ℝ)+θ) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun n : ℕ ↦ (2*(n:ℝ)+θ)/(n+θ)) atTop (𝓝 2) := by
    have hlim := (tendsto_const_nhds (x := (2:ℝ))).sub
      ((tendsto_const_nhds (x := (θ:ℝ))).div_atTop hden)
    rw [sub_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have : (n:ℝ) + θ ≠ 0 := (by positivity : 0 < (n:ℝ)+θ).ne'
    field_simp
    ring
  have hlim := ((Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp hfrac).const_mul
    (θ:ℝ)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm using (val m hm).symm

end Domains.Biology.PopulationGenetics.YuleImmigration
