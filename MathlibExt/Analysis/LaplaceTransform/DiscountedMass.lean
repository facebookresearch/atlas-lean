/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive roots of discounted integrals

Suppose the waiting time is almost everywhere measurable and almost everywhere strictly positive.
For an integrable, almost everywhere nonnegative weight with positive integral, the discounted
mass is strictly decreasing on the nonnegative axis. The waiting time need not be bounded or
have a density.
-/

@[expose] public section

open Set Filter MeasureTheory Real Topology

namespace EulerLotka

/-- The discounted mass at rate `r` is the integral of `w(x) exp(-r T(x))` against `μ`.
As usual the real integral is zero if the integrand is not integrable.

Sources: A. Olivier, arXiv:1602.06970v2, equations (10)–(11); weighted formulation here. -/
noncomputable def discountedMass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w T : α → ℝ) (r : ℝ) : ℝ := ∫ x, w x * exp (-(r * T x)) ∂μ

private theorem tilt_bound {r t z : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    ‖z * exp (-(r * t))‖ ≤ z := by
  rw [Real.norm_of_nonneg (mul_nonneg hz (exp_pos _).le)]
  exact mul_le_of_le_one_right hz (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ht)))

/-- Discounted mass is strictly decreasing on nonnegative rates. Every positive level below
the total mass is attained at exactly one positive rate.

* The weight is integrable and almost everywhere nonnegative, with positive integral.
* The waiting time is almost everywhere measurable and almost everywhere strictly positive.

Sources: A. Olivier, arXiv:1602.06970v2, proof of Theorem 4, p. 9; generalization here. -/
theorem discountedMass_roots {α : Type*} [MeasurableSpace α] {μ : Measure α} {w T : α → ℝ}
    (hw : Integrable w μ) (hw₀ : 0 ≤ᵐ[μ] w) (hm : 0 < ∫ x, w x ∂μ)
    (hT : AEMeasurable T μ) (ht : ∀ᵐ x ∂μ, 0 < T x) :
    StrictAntiOn (discountedMass μ w T) (Ici 0) ∧
      ∀ c ∈ Ioo 0 (∫ x, w x ∂μ), ∃! r, 0 < r ∧ discountedMass μ w T r = c := by
  let F (r : ℝ) (x : α) := w x * exp (-(r * T x))
  have meas (r : ℝ) : AEStronglyMeasurable (F r) μ :=
    (hw.aemeasurable.mul (Real.continuous_exp.measurable.comp_aemeasurable
      ((aemeasurable_const.mul hT).neg))).aestronglyMeasurable
  have bound (r : ℝ) (hr : 0 ≤ r) : ∀ᵐ x ∂μ, ‖F r x‖ ≤ w x := by
    filter_upwards [ht, hw₀] with x hx hz using tilt_bound hr hx.le hz
  have int (r : ℝ) (hr : 0 ≤ r) := hw.mono' (meas r) (bound r hr)
  have anti : StrictAntiOn (discountedMass μ w T) (Ici 0) := by
    intro s hs r hr hsr
    have le : F r ≤ᵐ[μ] F s := by
      filter_upwards [ht, hw₀] with x hx hz
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hz
    apply lt_of_le_of_ne (integral_mono_ae (int r hr) (int s hs) le)
    intro he
    have he' := (integral_eq_iff_of_ae_le (int r hr) (int s hs) le).mp he
    have zero : w =ᵐ[μ] 0 := by
      filter_upwards [he', ht] with x hx hxt
      by_contra ne
      have heq := exp_injective (mul_left_cancel₀ ne hx)
      nlinarith
    exact hm.ne' (by simpa using integral_congr_ae zero)
  refine ⟨anti, ?_⟩
  have cont : ContinuousOn (discountedMass μ w T) (Ici 0) := by
    intro r _
    change Tendsto (fun s => ∫ x, F s x ∂μ) (𝓝[Ici 0] r) (𝓝 (∫ x, F r x ∂μ))
    apply tendsto_integral_filter_of_dominated_convergence (F := F) w (.of_forall meas) _ hw
    · exact .of_forall fun x =>
        (continuous_const.mul (continuous_id.mul continuous_const).neg.rexp).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs using bound s hs
  have lim : Tendsto (discountedMass μ w T) atTop (𝓝 0) := by
    change Tendsto (fun r => ∫ x, F r x ∂μ) atTop (𝓝 0)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ => (0 : ℝ)) w (.of_forall meas)
      ((eventually_ge_atTop 0).mono fun r hr => bound r hr) hw (ht.mono fun x hx => by
        simpa [F] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const hx)).const_mul (w x))
  intro c hc
  have h0 : discountedMass μ w T 0 = ∫ x, w x ∂μ := by simp [discountedMass]
  obtain ⟨b, hb, hbc⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually (gt_mem_nhds hc.1))).exists
  obtain ⟨r, hr, hrc⟩ := intermediate_value_Icc' hb (cont.mono Icc_subset_Ici_self)
    (show c ∈ Icc _ _ from ⟨hbc.le, h0.symm ▸ hc.2.le⟩)
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, hrc⟩, fun s hs =>
    anti.injOn hs.1.le hr.1 (hs.2.trans hrc.symm)⟩
  rintro rfl
  exact hc.2.ne (hrc.symm.trans h0)

/-- Strict Jensen comparison of roots: the variable rate `q` is smaller than the reference
rate `r` under the following hypotheses.

* Speed `v` is integrable for a probability measure and almost surely belongs to a closed set `s`.
* Speed does not almost surely equal its mean.
* The response `g` is continuous and strictly concave on `s`, and `g ∘ v` is integrable.
* The variable-population response `H` is nonincreasing on `[0,∞)`, and `q,r ≥ 0`.
* At `r`, `H` equals the average of `g(v)`; at `q`, it equals `g` evaluated at the mean speed.

Sources: A. Olivier, arXiv:1602.06970v2, proof of Theorem 4, p. 9 (strict Jensen argument). -/
theorem root_lt_of_strictConcaveOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {v : α → ℝ} {s : Set ℝ} {g H : ℝ → ℝ} {r q : ℝ}
    (hv : Integrable v μ) (hs : IsClosed s) (hvs : ∀ᵐ x ∂μ, v x ∈ s)
    (hne : ¬v =ᵐ[μ] fun _ => ∫ x, v x ∂μ) (hg : StrictConcaveOn ℝ s g)
    (hgc : ContinuousOn g s) (hgi : Integrable (g ∘ v) μ) (hH : AntitoneOn H (Ici 0))
    (hr : 0 ≤ r) (hq : 0 ≤ q) (havg : H r = ∫ x, g (v x) ∂μ)
    (hlevel : H q = g (∫ x, v x ∂μ)) : q < r := by
  have h := hg.ae_eq_const_or_lt_map_average hgc hs hvs hv hgi
  simp only [average_eq_integral] at h
  have hlt := h.resolve_left hne
  by_contra! hqr
  exact (not_lt_of_ge (hH hr hq hqr)) (havg ▸ hlevel ▸ hlt)

end EulerLotka
