/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Setwise limits of measures and integrals

Testing the measures on measurable sets suffices to pass to a lower limit in nonnegative
integrals. For probability measures, the integrals of bounded measurable real tests converge:
they can be calculated by integrating the masses of their level sets.
-/

public section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {ν : ℕ → Measure X} {μ : Measure X}

/-- **Setwise convergence gives a lower bound for lower integrals.**
Suppose $\nu_n(A)\to\mu(A)$ for every measurable set of a measure space. For every
$f:X\to[0,\infty]$, its lower integral under $\mu$ is at most the lower limit of its lower
integrals under $\nu_n$. Neither measurability of $f$ nor finiteness of the measures is needed.

Source: derived here from approximation by finite-valued simple functions. The probability
case for measurable functions is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §7.5, Exercise 7.26(2), p. 67, https://bass.math.uconn.edu/. -/
theorem lintegral_le_liminf_of_setwise_tendsto
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) ≤ liminf (fun n ↦ ∫⁻ x, f x ∂ν n) atTop := by
  rw [lintegral_eq_nnreal f μ]
  refine iSup₂_le fun s hs ↦ ?_
  have ht : Tendsto (fun n ↦ (s.map ENNReal.ofNNReal).lintegral (ν n)) atTop
      (𝓝 ((s.map ENNReal.ofNNReal).lintegral μ)) := by
    simp_rw [SimpleFunc.map_lintegral]
    exact tendsto_finsetSum _ fun a _ ↦ ENNReal.Tendsto.const_mul
      (h _ (s.measurableSet_fiber a)) (Or.inr ENNReal.coe_ne_top)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [← SimpleFunc.lintegral_eq_lintegral]
  exact lintegral_mono hs

private lemma probability_limit [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))) :
    IsProbabilityMeasure μ := by
  apply isProbabilityMeasure_iff.mpr
  exact tendsto_nhds_unique (by simpa only [measure_univ] using h univ MeasurableSet.univ :
    Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 (μ univ))) tendsto_const_nhds

private lemma bounded_nonneg_test [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure μ]
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)))
    {f : X → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, 0 ≤ f x ∧ f x ≤ M) :
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let A (t : ℝ) := {x | t ≤ f x}
  have he (ρ : Measure X) [IsProbabilityMeasure ρ] : (∫ x, f x ∂ρ) =
      ∫ t in Ioc 0 M, ρ.real (A t) := by
    have hi : Integrable f ρ := (integrable_const M).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_of_nonneg (hb x).1] using (hb x).2)
    exact hi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x ↦ (hb x).1)
      (Eventually.of_forall fun x ↦ (hb x).2)
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Antitone.measurable
    exact fun t u htu ↦ measureReal_mono (fun _ hx ↦ htu.trans hx)
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · exact fun n ↦ Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  · exact Eventually.of_forall fun t ↦ (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (h _ (measurableSet_le measurable_const hf))

/-- **Bounded measurable real tests converge under a setwise limit of probability measures.**
Let $\nu_n$ be probability measures and $\mu$ a measure on the same measurable space.
If $\nu_n(A)\to\mu(A)$ for every measurable $A$, then for each bounded measurable real $f$,
$\int f\,d\nu_n\to\int f\,d\mu$. The whole-space test already forces $\mu(X)=1$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §7.5, Exercise 7.26(1), p. 67, https://bass.math.uconn.edu/. The explicit
real-valued formulation is proved here. -/
theorem tendsto_integral_bounded_of_setwise [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)))
    {f : X → ℝ} (hf : Measurable f) (hb : ∃ M, ∀ x, |f x| ≤ M) :
    Tendsto (fun n ↦ ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have := probability_limit h
  obtain ⟨M, hM⟩ := hb
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hM)
  have hb' (x : X) : 0 ≤ f x + M ∧ f x + M ≤ 2 * M := by
    have hx := abs_le.mp (hM x)
    constructor <;> linarith
  have ht := bounded_nonneg_test h (hf.add_const M) hb'
  have he (ρ : Measure X) [IsProbabilityMeasure ρ] : (∫ x, f x + M ∂ρ) = (∫ x, f x ∂ρ) + M := by
    rw [integral_add (hi ρ) (integrable_const M)]
    simp
  simp_rw [he] at ht
  simpa using ht.sub_const M

/-- **The integral of a nonnegative measurable function is bounded by the lower limit.**
Let $\nu_n$ be probability measures converging on each measurable set to a measure $\mu$.
For each measurable nonnegative real $f$, one has $\int f\,d\mu\le\liminf_n\int f\,d\nu_n$,
where these nonnegative integrals may be infinite. For every finite $R\ge0$, the integrals of
$\min(f,R)$ converge to the integral of $\min(f,R)$ under $\mu$.

Source: the lower bound is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §7.5, Exercise 7.26(2), p. 67, https://bass.math.uconn.edu/.
The assertion about truncations is derived here from part (1). -/
theorem probability_lintegral_le_liminf_of_setwise [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ A, MeasurableSet A → Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)))
    {f : X → ℝ≥0} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ≤ liminf (fun n ↦ ∫⁻ x, f x ∂ν n) atTop ∧
      ∀ R : ℝ≥0, Tendsto (fun n ↦ ∫ x, min (f x : ℝ) R ∂ν n) atTop
        (𝓝 (∫ x, min (f x : ℝ) R ∂μ)) := by
  refine ⟨lintegral_le_liminf_of_setwise_tendsto h _, fun R ↦ ?_⟩
  apply tendsto_integral_bounded_of_setwise h (hf.coe_nnreal_real.min measurable_const)
  refine ⟨R, fun x ↦ ?_⟩
  rw [abs_of_nonneg (le_min (f x).coe_nonneg R.coe_nonneg)]
  exact min_le_right _ _

end MeasureTheory
