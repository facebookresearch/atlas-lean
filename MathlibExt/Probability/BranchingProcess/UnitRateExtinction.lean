/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The extinction law of a unit-rate branching process

A law on extended nonnegative times permits an atom at infinity. The first-split equation
conditions on the exponential lifetime of the ancestor and uses the offspring PGF for the
maximum of the independent children's extinction times. In particular the differential
equation and strict positivity of the survival probability need not be postulated.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace MathlibExt.Probability.BranchingTime

/-- For a measure $H$ on extended nonnegative times, $Q(t)=H([0,\max(t,0)])$, taking
real mass (infinite mass is read as zero). In particular the possible atom at infinity is
not counted for any real $t$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1. -/
noncomputable def finiteCDF (H : Measure ℝ≥0∞) (t : ℝ) : ℝ := H.real (Iic (.ofReal t))

/-- The first-split equation for the extinction-time law $H$ and offspring law $\nu$, both
probability measures in its probabilistic interpretation. For $t\ge0$, its finite CDF $Q$
satisfies $Q(t)=e^{-t}\int_0^t e^u f(Q(u))\,du$, with $f(z)=\int z^k\,d\nu(k)$. This is
conditioning on the unit-rate exponential lifetime of the one initial particle: given its
lifetime $t-u$ and $k$ children, all $k$ independent subtrees must be extinct by age $u$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1 (model); first-split form. -/
def IsFirstSplitLaw (ν : Measure ℕ) (H : Measure ℝ≥0∞) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), finiteCDF H t = exp (-t) *
    ∫ u in 0..t, exp u * pgf id ν (finiteCDF H u)

private theorem cdf_mem (H : Measure ℝ≥0∞) [IsProbabilityMeasure H] (t : ℝ) :
    finiteCDF H t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  simp [finiteCDF]

private theorem pgf_mem (ν : Measure ℕ) [IsProbabilityMeasure ν] {z : ℝ} (hz : z ∈ Icc 0 1) :
    pgf id ν z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun n : ℕ => pow_nonneg hz.1 n), ?_⟩
  calc
    pgf id ν z ≤ ∫ _ : ℕ, (1 : ℝ) ∂ν := integral_mono
      (integrable_pow_of_abs_le_one measurable_id (by simpa [abs_of_nonneg hz.1] using hz.2))
      (integrable_const 1) (fun n => pow_le_one₀ hz.1 hz.2)
    _ = 1 := by simp

/-- For probability measures $\nu$ on offspring counts and $H$ on extended nonnegative times,
assume the unit-rate first-split equation and that the PGF of $\nu$ agrees on $[0,1]$ with a
continuous real function $f$. Then $S(t)=H((t,\infty])$ starts at one, is positive at every
$t\ge0$, and has derivative $1-S(t)-f(1-S(t))$ on the nonnegative half-line.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, equation (1). -/
theorem IsFirstSplitLaw.survival_equation {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] (h : IsFirstSplitLaw ν H)
    {f : ℝ → ℝ} (hf : Continuous f) (hpgf : EqOn (pgf id ν) f (Icc 0 1)) :
    let S := fun t : ℝ => H.real (Ioi (.ofReal t))
    S 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), 0 < S t ∧
      HasDerivWithinAt S (1 - S t - f (1 - S t)) (Ici 0) t := by
  let Q := finiteCDF H
  let g := fun u : ℝ => exp u * f (Q u)
  let I := fun t : ℝ => ∫ u in 0..t, g u
  have hQ (t : ℝ) : Q t ∈ Icc (0 : ℝ) 1 := cdf_mem H t
  have hfQ (t : ℝ) : f (Q t) ∈ Icc (0 : ℝ) 1 :=
    hpgf (hQ t) ▸ pgf_mem ν (hQ t)
  have hQm : Monotone Q := fun _ _ hab =>
    measureReal_mono (Iic_subset_Iic.mpr (ENNReal.ofReal_le_ofReal hab))
  have hgm : Measurable g := continuous_exp.measurable.mul (hf.measurable.comp hQm.measurable)
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have he := continuous_exp.intervalIntegrable (μ := volume) a b
    rw [intervalIntegrable_iff] at he ⊢
    exact he.mono' hgm.aestronglyMeasurable (ae_of_all _ (fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos u).le (hfQ u).1)]
      exact mul_le_of_le_one_right (exp_pos u).le (hfQ u).2))
  have hr (t : ℝ) (ht : 0 ≤ t) : Q t = exp (-t) * I t := by
    simpa only [Q, I, g, hpgf (cdf_mem H _)] using h t ht
  have hq0 : Q 0 = 0 := by simpa [I] using hr 0 le_rfl
  have hcontI : Continuous I := intervalIntegral.continuous_primitive hgi 0
  have hcontQ : Continuous Q := by
    have hfun : Q = fun t : ℝ => exp (-max t 0) * I (max t 0) := by
      funext t
      rcases le_total 0 t with ht | ht
      · simpa [max_eq_left ht] using hr t ht
      · simpa [Q, finiteCDF, ENNReal.ofReal_of_nonpos ht, max_eq_right ht] using hr 0 le_rfl
    rw [hfun]
    fun_prop
  have hcontg : Continuous g := continuous_exp.mul (hf.comp hcontQ)
  have hsurv (t : ℝ) : H.real (Ioi (.ofReal t)) = 1 - Q t := by
    simpa [Q, finiteCDF] using
      (measureReal_compl (μ := H) (measurableSet_Iic (a := ENNReal.ofReal t)))
  refine ⟨(hsurv 0).trans (by rw [hq0, sub_zero]), ?_⟩
  intro t ht
  have hcancel : exp (-t) * exp t = 1 := by rw [exp_neg, inv_mul_cancel₀ (exp_pos t).ne']
  have hi : I t ≤ exp t - 1 := by
    calc
      I t ≤ ∫ u in 0..t, exp u := intervalIntegral.integral_mono_on ht (hgi _ _)
        (continuous_exp.intervalIntegrable _ _) (fun u _ =>
          mul_le_of_le_one_right (exp_pos u).le (hfQ u).2)
      _ = exp t - 1 := by simp [integral_exp]
  have hlt : Q t < 1 := by
    rw [hr t ht]
    nlinarith [mul_le_mul_of_nonneg_left hi (exp_pos (-t)).le, exp_pos (-t)]
  have hD : HasDerivWithinAt Q (f (Q t) - Q t) (Ici 0) t := by
    have hder := (((hasDerivAt_id t).neg.exp).mul
      (hcontg.integral_hasStrictDerivAt 0 t).hasDerivAt).hasDerivWithinAt (s := Ici 0)
    refine (hder.congr hr (hr t ht)).congr_deriv ?_
    change exp (-t) * (-1) * I t + exp (-t) * (exp t * f (Q t)) = _
    rw [hr t ht, ← mul_assoc (exp (-t)) (exp t), hcancel]
    ring
  refine ⟨by simpa [hsurv] using sub_pos.mpr hlt, ?_⟩
  simp only [hsurv, sub_sub_cancel]
  convert hD.const_sub 1 using 1
  ring

/-- For any finite measure on extended nonnegative extinction times, the probability mass above
real time $t$ converges as $t\to\infty$ to the mass of $\{\infty\}$ (in real coordinates).

Sources: Derived here by continuity of measure from above; Avan, Grosjean and Huillet,
arXiv:1402.5389v1, §2.1, interpretation of the supercritical limit. -/
theorem survival_limit_mass_top (H : Measure ℝ≥0∞) [IsFiniteMeasure H] :
    Tendsto (fun t : ℝ => H.real (Ioi (.ofReal t))) atTop (𝓝 (H.real {⊤})) := by
  let s := fun t : ℝ => Ioi (ENNReal.ofReal t)
  have hs : Antitone s := fun _ _ hab => Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal hab)
  have hi : (⋂ t : ℝ, s t) = {⊤} := by
    ext x
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      have h' := h x.toReal
      change ENNReal.ofReal x.toReal < x at h'
      rw [ENNReal.ofReal_toReal hx] at h'
      exact lt_irrefl _ h'
    · rintro rfl t
      exact ENNReal.ofReal_lt_top
  have ht := tendsto_measure_iInter_atTop (μ := H) (s := s)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) hs ⟨0, measure_ne_top _ _⟩
  rw [hi] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

end MathlibExt.Probability.BranchingTime
