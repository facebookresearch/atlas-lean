/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import MathlibExt.Probability.Distributions.ExponentialMoments
public import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue

/-!
# The reproduction transform of an age-dependent branching law

The transform discounts the offspring count at the parent's death. Lifetime and offspring
need not be independent. Dominated convergence and strict decrease give a unique positive root.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AgeDependentBranching

/-- One individual's mark is a strictly positive finite real lifetime paired with a natural
number of children, possibly zero. No independence between these two coordinates is implicit.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, §1, (1.1). -/
abbrev LifeMark := Ioi (0 : ℝ) × ℕ

/-- For a measure on lifetime–offspring pairs, its reproduction transform at real `s` is
`∫ L exp(-sT)`. The real Bochner integral is zero if not integrable; in particular, for `s ≥ 0`
an integrable offspring count suffices for the expectation to exist.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.3). -/
noncomputable def reproductionTransform (ν : Measure LifeMark) (s : ℝ) : ℝ :=
  ∫ p, (p.2 : ℝ) * Real.exp (-s * p.1.1) ∂ν

private lemma discount_bound {s : ℝ} (hs : 0 ≤ s) (p : LifeMark) :
    ‖(p.2 : ℝ) * Real.exp (-s * p.1.1)‖ ≤ (p.2 : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) p.1.property.le))

private lemma discount_meas (s : ℝ) :
    Measurable (fun p : LifeMark ↦ (p.2 : ℝ) * Real.exp (-s * p.1.1)) := by fun_prop

private lemma transform_continuousOn {ν : Measure LifeMark}
    (hint : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν) :
    ContinuousOn (reproductionTransform ν) (Ici 0) := by
  intro s _
  apply tendsto_integral_filter_of_dominated_convergence (fun p : LifeMark ↦ (p.2 : ℝ))
  · exact .of_forall fun r ↦ (discount_meas r).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr using ae_of_all _ (discount_bound hr)
  · exact hint
  · exact ae_of_all _ fun p ↦ (by fun_prop :
      Continuous (fun r : ℝ ↦ (p.2 : ℝ) * Real.exp (-r * p.1.1))).continuousWithinAt

private lemma transform_tendsto_zero {ν : Measure LifeMark}
    (hint : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν) :
    Tendsto (reproductionTransform ν) atTop (𝓝 0) := by
  rw [← integral_zero LifeMark ℝ (μ := ν)]
  apply tendsto_integral_filter_of_dominated_convergence (fun p : LifeMark ↦ (p.2 : ℝ))
  · exact .of_forall fun r ↦ (discount_meas r).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr using ae_of_all _ (discount_bound hr)
  · exact hint
  · refine ae_of_all _ fun p ↦ ?_
    have h : Tendsto (fun r : ℝ ↦ -(r * p.1.1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const p.1.property)
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp h).const_mul (p.2 : ℝ)

private lemma transform_strictAntiOn {ν : Measure LifeMark}
    (hint : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν)
    (hm : 1 < ∫ p : LifeMark, (p.2 : ℝ) ∂ν) :
    StrictAntiOn (reproductionTransform ν) (Ici 0) := by
  intro r hr s hs hrs
  let F (a : ℝ) (p : LifeMark) := (p.2 : ℝ) * Real.exp (-a * p.1.1)
  have hi (a : ℝ) (ha : 0 ≤ a) : Integrable (F a) ν :=
    hint.mono' (discount_meas a).aestronglyMeasurable (ae_of_all _ (discount_bound ha))
  have he (p : LifeMark) : Real.exp (-s * p.1.1) < Real.exp (-r * p.1.1) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hrs) p.1.property)
  have hle : F s ≤ᵐ[ν] F r := ae_of_all _ fun p ↦
    mul_le_mul_of_nonneg_left (he p).le (Nat.cast_nonneg _)
  apply lt_of_le_of_ne (integral_mono_ae (hi s hs) (hi r hr) hle)
  intro h
  have heq := (integral_eq_iff_of_ae_le (hi s hs) (hi r hr) hle).mp h
  have hz : (fun p : LifeMark ↦ (p.2 : ℝ)) =ᵐ[ν] 0 := by
    filter_upwards [heq] with p hp
    exact (mul_eq_mul_left_iff.mp hp).resolve_left (he p).ne
  have := integral_congr_ae hz
  simp at this
  linarith

/-- A law of strictly positive finite lifetimes and natural offspring counts with finite
integrable offspring mean strictly above one has exactly one positive solution `s` of
`E[L exp(-sT)] = 1`. The integral proof also applies to measures not normalized to mass one.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.1), (1.3) and the text after it. -/
theorem existsUnique_malthusianParameter (ν : Measure LifeMark)
    (hint : Integrable (fun p : LifeMark ↦ (p.2 : ℝ)) ν)
    (hm : 1 < ∫ p : LifeMark, (p.2 : ℝ) ∂ν) :
    ∃! s : ℝ, 0 < s ∧ reproductionTransform ν s = 1 := by
  have h0 : 1 < reproductionTransform ν 0 := by simpa [reproductionTransform] using hm
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((transform_tendsto_zero hint).eventually_lt_const zero_lt_one)).exists
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' hb.le
    ((transform_continuousOn hint).mono (Icc_subset_Ici_self : Icc 0 b ⊆ Ici 0))
    (show (1 : ℝ) ∈ Icc (reproductionTransform ν b) (reproductionTransform ν 0) from
      ⟨hb'.le, h0.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, heq⟩, ?_⟩
  · rintro rfl
    exact h0.ne heq.symm
  · intro r hr
    exact (transform_strictAntiOn hint hm).injOn hr.1.le hs.1 (hr.2.trans heq.symm)

/-- For a positive rate `β`, suppose the positive lifetime has the exponential law of rate `β`
and is independent of the real-valued offspring count. For every nonnegative discount `s`,
the reproduction transform equals the mean offspring count times `β/(β+s)`. Both integrals
use the totalized real expectation; no normalization of an infinite mean to a finite one
is asserted.

Sources: Bocharov, Harris and Mallein, arXiv:2410.02444v2, (1.3) and Remark 2.3;
transform evaluated here from the exponential density. -/
theorem reproductionTransform_exponential {ν : Measure LifeMark} {β s : ℝ} (hβ : 0 < β)
    (hs : 0 ≤ s) (hT : ProbabilityTheory.HasLaw (fun p : LifeMark ↦ p.1.1)
      (ProbabilityTheory.expMeasure β) ν)
    (hind : ProbabilityTheory.IndepFun (fun p : LifeMark ↦ (p.2 : ℝ)) (fun p ↦ p.1.1) ν) :
    reproductionTransform ν s = (∫ p : LifeMark, (p.2 : ℝ) ∂ν) * (β / (β + s)) := by
  let g (x : ℝ) := Real.exp (-s * x)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have h := hind.integral_comp_mul_comp (f := id) (g := g) (by fun_prop) hT.aemeasurable
    measurable_id.aestronglyMeasurable hg.aestronglyMeasurable
  change reproductionTransform ν s = (∫ p : LifeMark, (p.2 : ℝ) ∂ν) *
    ∫ p : LifeMark, g p.1.1 ∂ν at h
  have heq := hT.integral_comp hg.aestronglyMeasurable
  change (∫ p : LifeMark, g p.1.1 ∂ν) = ∫ x, g x ∂ProbabilityTheory.expMeasure β at heq
  rw [h, heq, ProbabilityTheory.integral_expMeasure_eq_setIntegral hβ]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ β * Real.exp (-(β + s) * x))
    (fun x _ ↦ by dsimp [g]; rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring),
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(β + s) < 0) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

end AgeDependentBranching
