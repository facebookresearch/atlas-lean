/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic.NormNum

/-! # Jumps of a monotone integrand are corners of its primitive -/

public section

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology

namespace RealAnalysis

/-- **One-sided slopes of a monotone function's primitive.** If $f$ is nondecreasing on the real
line and $F(y)=\int_a^y f(t)\,dt$, the left and right derivatives of $F$ at every real $x$
are the respective left and right limits of $f$ there.

Source: derived here in connection with Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(a), p. 206. The exercise asks for nondifferentiability at an
interior discontinuity, not for these two evaluations. -/
theorem primitive_oneSidedDerivs {f : ℝ → ℝ} (hf : Monotone f) (a x : ℝ) :
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (leftLim f x) (Iic x) x ∧
    HasDerivWithinAt (fun y => ∫ t in a..y, f t) (rightLim f x) (Ici x) x := by
  have hmeas := hf.measurable.aestronglyMeasurable (μ := volume)
  refine ⟨integral_hasDerivWithinAt_of_tendsto_ae_right (t := Iic x) hf.intervalIntegrable
    hmeas.stronglyMeasurableAtFilter ((hf.tendsto_leftLim x).mono_left ?_),
    integral_hasDerivWithinAt_of_tendsto_ae_right (t := Ioi x) hf.intervalIntegrable
      hmeas.stronglyMeasurableAtFilter ((hf.tendsto_rightLim x).mono_left inf_le_left)⟩
  -- In the left-hand FTC the closed half-line can be punctured almost everywhere.
  refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (le_principal_iff.mpr ?_)
  filter_upwards [mem_inf_of_left (self_mem_nhdsWithin : Iic x ∈ 𝓝[≤] x),
    mem_inf_of_right (volume.ae_ne x)] with y hy hne
  exact lt_of_le_of_ne hy hne

private theorem primitive_diff_iff {f : ℝ → ℝ} (hf : Monotone f) (a x : ℝ) :
    DifferentiableAt ℝ (fun y => ∫ t in a..y, f t) x ↔ ContinuousAt f x := by
  obtain ⟨hL, hR⟩ := primitive_oneSidedDerivs hf a x
  rw [hf.continuousAt_iff_leftLim_eq_rightLim]
  constructor
  · intro hd
    have H := hd.hasDerivAt
    exact ((hL.derivWithin (uniqueDiffWithinAt_Iic x)).symm.trans
      (H.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x))).trans
      ((H.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
        (hR.derivWithin (uniqueDiffWithinAt_Ici x)))
  · intro heq
    rw [heq] at hL
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    exact h.differentiableAt

/-- **A monotone integrand is continuous precisely where its primitive is differentiable.**
Let $f$ be nondecreasing on a closed real interval $[a,b]$ and let $a<x<b$. At $x$ the
function $y\mapsto\int_a^y f(t)\,dt$ is differentiable if and only if $f$ is continuous.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(a), p. 206, for failure of differentiability at an interior
discontinuity. The converse uses the fundamental theorem of calculus. -/
theorem differentiableAt_primitive_iff_continuousAt {f : ℝ → ℝ} {a b x : ℝ}
    (hf : MonotoneOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    DifferentiableAt ℝ (fun y => ∫ t in a..y, f t) x ↔ ContinuousAt f x := by
  have hab := hx.1.le.trans hx.2.le
  let g := IccExtend hab ((Icc a b).domRestrict f)
  have hg : Monotone g := Monotone.IccExtend hab (fun u v huv => hf u.property v.property huv)
  have heq {y : ℝ} (hy : y ∈ Icc a b) : g y = f y := IccExtend_of_mem hab _ hy
  have he : g =ᶠ[𝓝 x] f := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using heq hy
  have hp : (fun y => ∫ t in a..y, g t) =ᶠ[𝓝 x] (fun y => ∫ t in a..y, f t) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact integral_congr fun t ht => heq (uIcc_subset_Icc (left_mem_Icc.mpr hab) hy ht)
  rw [← hp.differentiableAt_iff, primitive_diff_iff hg]
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

/-- **A continuous primitive with a prescribed countable set of corners.** For every countable
set $S$ of real numbers there is a nondecreasing real function $f$ with values in $[0,1]$
such that its primitive $F(x)=\int_0^x f(t)\,dt$ is continuous on the line and has a
derivative at $x$ exactly when $x\notin S$.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §5.3, Exercise 5.3.12(b), p. 206, which asks for a continuous function with no
derivative at the rational points of the unit interval, using an increasing integrand.
Prescribing exactly any countable set on the whole line, with $0\le f\le 1$, is derived here. -/
theorem exists_monotone_primitive_with_corners {s : Set ℝ} (hs : s.Countable) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      Continuous (fun y => ∫ t in (0 : ℝ)..y, f t) ∧
      ∀ x, DifferentiableAt ℝ (fun y => ∫ t in (0 : ℝ)..y, f t) x ↔ x ∉ s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, monotone_const, by simp, by simp [continuous_const], ?_⟩
    simp
  obtain ⟨v, rfl⟩ := hs.exists_eq_range hne
  let p : unitInterval := ⟨1 / 2, by norm_num [mem_Icc]⟩
  have hp0 : p ≠ 0 := by intro H; have := congrArg Subtype.val H; norm_num [p] at this
  have hp1 : p ≠ 1 := by intro H; have := congrArg Subtype.val H; norm_num [p] at this
  let μ := (ProbabilityTheory.geometricMeasure p).map v
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_from_nat (f := v)).aemeasurable).mpr inferInstance
  let f := ProbabilityTheory.cdf μ
  refine ⟨f, f.mono, fun x => ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩,
    continuous_primitive (fun _ _ => f.mono.intervalIntegrable) 0, fun x => ?_⟩
  rw [primitive_diff_iff f.mono, f.mono.continuousAt_iff_leftLim_eq_rightLim, f.rightLim_eq]
  have hatom : μ {x} = ENNReal.ofReal (f x - leftLim f x) := by
    simpa only [ProbabilityTheory.measure_cdf, f] using f.measure_singleton x
  have hiff : leftLim f x = f x ↔ μ {x} = 0 := by
    rw [hatom, ENNReal.ofReal_eq_zero]
    have := f.mono.leftLim_le (x := x) le_rfl
    constructor <;> intro h <;> linarith
  rw [hiff, show μ {x} = ProbabilityTheory.geometricMeasure p (v ⁻¹' {x}) from
    Measure.map_apply measurable_from_nat (measurableSet_singleton x)]
  constructor
  · rintro hmass ⟨n, rfl⟩
    have hsub : ({n} : Set ℕ) ⊆ v ⁻¹' {v n} := singleton_subset_iff.mpr rfl
    have hle := measure_mono (μ := ProbabilityTheory.geometricMeasure p) hsub
    rw [hmass, ProbabilityTheory.geometricMeasure_singleton hp0] at hle
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr
      (ProbabilityTheory.geometricMeasure_pos hp0 hp1 n))) hle
  · intro hx
    have hpre : v ⁻¹' ({x} : Set ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun n hn => hx ⟨n, hn⟩
    simp [hpre]

end RealAnalysis
