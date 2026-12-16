/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp

/-!
# The maximum of independent exponential random variables

For finitely many, and at least one, independent real random variables `X i`, the maximum
`⨆ i, X i` has the distribution function `t ↦ ∏ i, P(X i ≤ t)`. For `m ≥ 1` independent
exponential random variables with a common rate `r > 0`, the maximum has expectation
`(1 + 1/2 + ⋯ + 1/m) / r`, so the `i`-th of them adds `1 / (i r)` to the expected maximum.

## Main results

* `ProbabilityTheory.iIndepFun.measureReal_iSup_le`: the distribution function of the maximum of
  independent real random variables.
* `ProbabilityTheory.integral_iSup_of_hasLaw_expMeasure`: the expected maximum of independent
  exponential random variables with a common rate.

## Implementation notes

The expectation is computed with the layer-cake formula
`Integrable.integral_eq_integral_meas_lt`: for `t > 0` the maximum exceeds `t` with probability
`1 - (1 - e^{-r t})^m`, and `t ↦ r⁻¹ ∑_{j < m} (1 - e^{-r t})^{j+1} / (j + 1)` is an
antiderivative of that function, by the geometric sum `geom_sum_mul`.

`Reliability.parallel_survival_eq_finset` (`MathlibExt/Probability/Reliability/SystemSurvival.lean`)
is related: it states the complementary survival form,
`P(∃ i ∈ s, x < T i) = 1 - ∏_{i ∈ s} (1 - P(x < T i))`, for independent measurable `T i` on a
probability space. `iIndepFun.measureReal_iSup_le` takes no measurability hypothesis and no
probability-measure instance, and is stated for the event `⨆ i, X i ≤ t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Finset Real

namespace ProbabilityTheory

/-- **Distribution function of a maximum of independent random variables.** For finitely many,
at least one, independent real random variables $X_i$ and every real $t$,

$$P\big(\max_i X_i \le t\big) = \prod_i P(X_i \le t).$$

Source: derived here: $\{\max_i X_i \le t\} = \bigcap_i \{X_i \le t\}$, and independence
makes the probability of the intersection the product of the probabilities. -/
theorem iIndepFun.measureReal_iSup_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} (hind : iIndepFun X μ) (t : ℝ) :
    μ.real {ω | ⨆ i, X i ω ≤ t} = ∏ i, μ.real {ω | X i ω ≤ t} := by
  have hset : {ω | ⨆ i, X i ω ≤ t} = ⋂ i, X i ⁻¹' Iic t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    exact ciSup_le_iff (Set.finite_range fun i => X i ω).bddAbove
  rw [hset, measureReal_def, hind.meas_iInter fun i => ⟨Iic t, measurableSet_Iic, rfl⟩,
    ENNReal.toReal_prod]
  rfl

-- `∑_{k=1}^{m} 1/k = ∑_{j < m} 1/(j + 1)`.
private theorem sum_Icc_inv_eq_sum_range (m : ℕ) :
    ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹ = ∑ j ∈ range m, ((j : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    push_cast
    ring

-- `∫_{t > 0} (1 - (1 - e^{-r t})^m) dt = (∑_{k=1}^{m} 1/k) / r`.
private theorem integral_one_sub_one_sub_exp_pow {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - (1 - exp (-(r * t))) ^ m) =
      (∑ k ∈ Icc 1 m, (k : ℝ)⁻¹) / r := by
  set g : ℝ → ℝ := fun t =>
    r⁻¹ * ∑ j ∈ range m, (1 - exp (-(r * t))) ^ (j + 1) / ((j : ℝ) + 1) with hg
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (1 - (1 - exp (-(r * t))) ^ m) t := by
    intro t _
    have hu : HasDerivAt (fun s : ℝ => 1 - exp (-(r * s))) (r * exp (-(r * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(r * s)) (-r) t := by
        simpa using ((hasDerivAt_id t).const_mul r).fun_neg
      convert h1.exp.const_sub 1 using 1
      ring
    have hsum : HasDerivAt
        (fun s => ∑ j ∈ range m, (1 - exp (-(r * s))) ^ (j + 1) / ((j : ℝ) + 1))
        (∑ j ∈ range m, (1 - exp (-(r * t))) ^ j * (r * exp (-(r * t)))) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have h := (hu.pow (j + 1)).div_const ((j : ℝ) + 1)
      convert h using 1
      push_cast
      field_simp
    convert hsum.const_mul r⁻¹ using 1
    have hgeom := geom_sum_mul (1 - exp (-(r * t))) m
    rw [← sum_mul]
    field_simp
    linear_combination hgeom
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - (1 - exp (-(r * t))) ^ m := by
    intro t ht
    have h1 : 0 ≤ 1 - exp (-(r * t)) := by
      rw [sub_nonneg, exp_le_one_iff, Left.neg_nonpos_iff]
      exact mul_nonneg hr.le (le_of_lt ht)
    have h2 : 1 - exp (-(r * t)) ≤ 1 := by linarith [exp_pos (-(r * t))]
    linarith [pow_le_one₀ h1 h2 (n := m)]
  have hlim : Tendsto g atTop (𝓝 (r⁻¹ * ∑ j ∈ range m, (1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1))) := by
    have hexp : Tendsto (fun t : ℝ => 1 - exp (-(r * t))) atTop (𝓝 1) := by
      have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun j _ => ?_)
    exact (hexp.pow (j + 1)).div_const _
  have hg0 : g 0 = 0 := by simp [hg]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, hg0, sub_zero,
    sum_Icc_inv_eq_sum_range, div_eq_inv_mul]
  simp [one_div]

/-- **Expected maximum of independent exponential random variables.** Let $m \ge 1$ and
let $X_1, \dots, X_m$ be independent random variables with the exponential law of a common rate
$r > 0$. Then

$$\mathbb E\big[\max(X_1, \dots, X_m)\big] = \frac1r \sum_{k=1}^{m} \frac1k.$$

Source: B. A. Alpay and M. M. Desai, *Effects of selection stringency on the outcomes of directed
evolution*, PLoS ONE 19 (2024) e0311438 (the published version, read on PubMed Central,
PMC11472920), Results, "Diversification can help explore heterogeneous DFEs", state the formula.
The proof is derived here: by independence $P(\max_i X_i \le t) = (1 - e^{-r t})^m$ for
$t \ge 0$, and the layer-cake formula gives
$\mathbb E[\max_i X_i] = \int_0^\infty \big(1 - (1 - e^{-r t})^m\big) \, dt$, which equals
$\frac1r \sum_{k=1}^m \frac1k$. -/
theorem integral_iSup_of_hasLaw_expMeasure {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, HasLaw (X i) (expMeasure r) μ)
    (hind : iIndepFun X μ) :
    ∫ ω, ⨆ i, X i ω ∂μ = (∑ k ∈ Icc 1 (Fintype.card ι), (k : ℝ)⁻¹) / r := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hbdd (ω : Ω) : BddAbove (range fun i => X i ω) := (Set.finite_range _).bddAbove
  have hmeas : Measurable fun ω => ⨆ i, X i ω := Measurable.iSup hX
  have hnn : ∀ i, 0 ≤ᵐ[μ] X i := by
    intro i
    have h0 : μ.real {ω | X i ω ≤ 0} = 0 := by
      rw [measureReal_le_of_hasLaw_expMeasure hr (hlaw i) le_rfl]
      simp
    have h0' : μ {ω | X i ω ≤ 0} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).1 h0
    refine measure_mono_null (fun ω (hω : ¬ 0 ≤ X i ω) => ?_) h0'
    exact (not_le.1 hω).le
  have hsup_nn : 0 ≤ᵐ[μ] fun ω => ⨆ i, X i ω := by
    filter_upwards [hnn i₀] with ω hω
    exact hω.trans (le_ciSup (hbdd ω) i₀)
  have hint : Integrable (fun ω => ⨆ i, X i ω) μ := by
    refine Integrable.mono' (integrable_finsetSum univ fun i _ =>
      ((hlaw i).integrable_of_expMeasure hr).abs) hmeas.aestronglyMeasurable ?_
    filter_upwards [hsup_nn] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω]
    refine ciSup_le fun i => ?_
    exact (le_abs_self _).trans (single_le_sum (f := fun j => |X j ω|)
      (fun j _ => abs_nonneg _) (mem_univ i))
  rw [hint.integral_eq_integral_meas_lt hsup_nn, ← integral_one_sub_one_sub_exp_pow hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hcompl : {ω | t < ⨆ i, X i ω} = {ω | ⨆ i, X i ω ≤ t}ᶜ := by
    ext ω
    simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hmeas measurable_const),
    hind.measureReal_iSup_le t]
  simp_rw [measureReal_le_of_hasLaw_expMeasure hr (hlaw _) (le_of_lt (mem_Ioi.1 ht))]
  rw [prod_const, card_univ]

end ProbabilityTheory
