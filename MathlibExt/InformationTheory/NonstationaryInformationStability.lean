/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries

namespace InformationTheory

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped Topology ENNReal

private lemma smallVariance (v : ℕ → ℝ) (v0 : ∀ i, 0 ≤ v i)
    (s : Summable (fun i => v i / (i + 1 : ℝ) ^ 2)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, v i) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  let f := fun (n i : ℕ) => if i<n then v i/(n:ℝ)^2 else 0
  have dom n i : ‖f n i‖ ≤ v i / (i + 1 : ℝ) ^ 2 := by
    dsimp only [f]; split <;> rename_i h
    · rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (v0 _) (sq_nonneg _))]
      apply div_le_div_of_nonneg_left (v0 _) (by positivity); gcongr; exact_mod_cast h
    · simp [div_nonneg (v0 _) (sq_nonneg _)]
  have pt i : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    have limit := tendsto_const_nhds (x := v i) |>.div_atTop
      ((tendsto_pow_atTop (by decide : 2≠0)).comp tendsto_natCast_atTop_atTop)
    apply limit.congr'; filter_upwards [eventually_gt_atTop i] with n hn; simp [f,hn]
  have tt := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) s pt (Eventually.of_forall dom)
  have e n : (∑' i, f n i) = (∑ i ∈ range n, v i) / (n : ℝ) ^ 2 := by
    rw [tsum_eq_sum (s := range n) (fun i hi => show f n i = 0 from
        ite_eq_right (fun h => hi (mem_range.mpr h))),
      sum_div]; exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  simpa only [tsum_zero,funext e] using tt

-- On finite alphabets each single-use term of the second moment of the information density is
-- at most `4`, whatever the joint law; this makes the variance criterion automatic.
private lemma termBound {X Y : Type*} (p : PMF (X × Y)) (z : X × Y) :
    (p z).toReal *
      log ((p z).toReal / ((p.map Prod.fst z.1).toReal * (p.map Prod.snd z.2).toReal)) ^ 2
      ≤ 4 := by
  have a0 : 0 ≤ (p z).toReal := ENNReal.toReal_nonneg
  rcases a0.eq_or_lt with h | h
  · rw [← h]; norm_num
  have hx : (p z).toReal ≤ (p.map Prod.fst z.1).toReal := by
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    rw [PMF.map_apply]
    exact le_trans (by simp) (le_tsum _ z)
  have hy : (p z).toReal ≤ (p.map Prod.snd z.2).toReal := by
    apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    rw [PMF.map_apply]
    exact le_trans (by simp) (le_tsum _ z)
  have one {q : ℝ≥0∞} (hq : q ≤ 1) : q.toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have px := h.trans_le hx
  have py := h.trans_le hy
  rw [Real.log_div h.ne' (mul_pos px py).ne', Real.log_mul px.ne' py.ne']
  have la := Real.log_le_log h hx
  have lb := Real.log_le_log h hy
  have lx := Real.log_nonpos px.le (one (PMF.coe_le_one _ _))
  have ly := Real.log_nonpos py.le (one (PMF.coe_le_one _ _))
  have key : (log (p z).toReal - (log (p.map Prod.fst z.1).toReal +
      log (p.map Prod.snd z.2).toReal)) ^ 2 ≤ log (p z).toReal ^ 2 := by nlinarith
  have rp := abs_lt.mp
    (Real.abs_log_mul_self_rpow_lt _ (1/2) h (one (PMF.coe_le_one _ _)) (by norm_num))
  have sq : ((p z).toReal ^ (1/2:ℝ)) ^ 2 = (p z).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul a0]; norm_num
  have small : (p z).toReal * log (p z).toReal ^ 2 < 4 := by
    calc (p z).toReal * log (p z).toReal ^ 2
          = (log (p z).toReal * (p z).toReal ^ (1/2:ℝ)) ^ 2 := by rw [mul_pow, sq]; ring
      _ < 4 := by nlinarith [rp.1, rp.2]
  exact (mul_le_mul_of_nonneg_left key a0).trans small.le

/-- **Information density concentrates for independent, nonidentical channel uses.**
At use $j$, a pair on finite input and output alphabets, with measurable singletons,
has joint law $P_j$ and natural-log
information density $L_j=\log(P_j(X_j,Y_j)/(P_{j,X}(X_j)P_{j,Y}(Y_j)))$ on its support.
Under independent uses on a probability space, suppose the mean of the first $n$ single-use
mutual informations converges to $C$. Then the normalized block information density converges
in probability to $C$. The joint laws may change arbitrarily with the use index.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §19.5, Theorem 19.16, (19.25) and (19.27)–(19.28), pp. 386–387, with
zero-based indexing.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nonstationary_information_stability {X Y Ω : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ → PMF (X × Y))
    (Z : ℕ → Ω → X × Y) (law : ∀ j, HasLaw (Z j) (p j).toMeasure μ)
    (ind : iIndepFun Z μ) (C : ℝ) :
    let score := fun j (z : X × Y) =>
      log ((p j z).toReal / (((p j).map Prod.fst z.1).toReal * ((p j).map Prod.snd z.2).toReal))
    let I := fun j => ∑ z, (p j z).toReal * score j z
    let L := fun j ω => score j (Z j ω)
    Tendsto (fun n : ℕ => (∑ j ∈ range n, I j) / n) atTop (𝓝 C) →
      TendstoInMeasure μ (fun n ω => (∑ j ∈ range n, L j ω) / n) atTop (fun _ => C) := by
  intro score I L means
  have m j : Measurable (score j) := measurable_of_countable _
  have lp j : MemLp (L j) 2 μ := (law j).memLp_comp
    (MemLp.of_bound (m j).aestronglyMeasurable (∑ z, ‖score j z‖)
      (ae_of_all _ fun z => single_le_sum (fun i _ => norm_nonneg _) (mem_univ z)))
  have bd j : variance (L j) μ ≤ 4 * Fintype.card (X × Y) := by
    refine (variance_le_expectation_sq (lp j).aestronglyMeasurable).trans ?_
    have e : μ[L j ^ 2] = ∑ z, (p j z).toReal * score j z ^ 2 := by
      have t := (law j).integral_comp (f := fun z => score j z ^ 2)
        ((m j).pow_const 2).aestronglyMeasurable
      rw [PMF.integral_eq_sum] at t; exact t
    rw [e]
    calc _ ≤ ∑ _z : X × Y, (4:ℝ) := sum_le_sum fun z _ => termBound (p j) z
      _ = _ := by simp [mul_comm]
  have vs : Summable (fun j => variance (L j) μ / (j + 1 : ℝ) ^ 2) := by
    have s : Summable (fun j : ℕ => 4 * Fintype.card (X × Y) * (1 / ((j:ℝ) + 1) ^ 2)) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (variance_nonneg ..) (by positivity))
      (fun j => ?_) s
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (bd j) (by positivity)
  have av j : (∫ ω, L j ω ∂μ) = I j := by
    have t := (law j).integral_comp (m j).aestronglyMeasurable
    rw [PMF.integral_eq_sum] at t; exact t
  let F := fun n ω => (∑ j ∈ range n, L j ω)/(n:ℝ)
  have fi n : MemLp (F n) 2 μ := by
    simp only [F,div_eq_mul_inv]; exact (memLp_finsetSum _ (fun i _ => lp i)).mul_const _
  have ef n : (∫ ω, F n ω ∂μ) = (∑ j ∈ range n, I j)/(n:ℝ) := by
    dsimp only [F]
    rw [integral_div,integral_finsetSum _ (fun i _ => (lp i).integrable (by norm_num))]
    simp_rw [av]
  have var n : variance (F n) μ = (∑ j ∈ range n, variance (L j) μ)/(n:ℝ)^2 := by
    have e : F n = fun ω => (∑ j ∈ range n, L j) ω*(n:ℝ)⁻¹ := by funext ω; simp [F,div_eq_mul_inv]
    rw [e,variance_mul_const,IndepFun.variance_sum (fun j _ => lp j)
      (fun i _ j _ hij => (ind.indepFun hij).comp (m i) (m j))]; ring
  have lim := smallVariance (fun j => variance (L j) μ) (fun j => variance_nonneg ..) vs
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  have close := (Metric.tendsto_nhds.mp means) (ε/2) (by positivity)
  have le : ∀ᶠ n in atTop, μ {ω | ε ≤ dist (F n ω) C} ≤
      ENNReal.ofReal (((∑ j ∈ range n, variance (L j) μ)/(n:ℝ)^2)/(ε/2)^2) := by
    filter_upwards [close] with n hn
    calc _ ≤ μ {ω | ε/2 ≤ |F n ω-∫ ω, F n ω ∂μ|} := by
           apply measure_mono; intro ω h; have := dist_triangle (F n ω) (∫ ω, F n ω ∂μ) C
           change ε ≤ dist (F n ω) C at h; rw [ef] at this ⊢
           change ε/2 ≤ |F n ω-(∑ j ∈ range n, I j)/n|
           simp only [Real.dist_eq] at this hn h; linarith
         _ ≤ _ := by simpa only [var] using meas_ge_le_variance_div_sq (fi n) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => bot_le) le
  simpa [Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (lim.div_const ((ε/2)^2))

end InformationTheory
