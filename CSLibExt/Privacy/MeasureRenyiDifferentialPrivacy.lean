/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Privacy.RenyiDifferentialPrivacy
public import MathlibExt.InformationTheory.RenyiDivergence
public import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# Rényi divergence of finite distributions as a divergence of measures

On a finite type with measurable singletons, the Rényi moment and divergence of finite
distributions (`renyiMoment`, `renyiDiv` in this namespace) agree with the measure-level ones
of `MathlibExt.InformationTheory.RenyiDivergence` evaluated at `PMF.toMeasure`, at every real
order: `Support P Q` is absolute continuity `P.toMeasure ≪ Q.toMeasure`, on support and above
order `1` the measure-level moment `∫⁻ x, (∂P/∂Q) x ^ α ∂Q` is the finite sum
`∑ w, P w ^ α / Q w ^ (α - 1)` (a shared zero contributes `0`), and both definitions are `⊤`
off support and at orders `α ≤ 1`.
Consequently `IsRDP` is a bound on the measure-level divergence of the mechanism's laws.

## Main results

* `support_iff_absolutelyContinuous`: support inclusion is absolute continuity.
* `renyiMoment_toMeasure_of_support`, `coe_renyiMoment_toMeasure`: the moments agree.
* `renyiDiv_toMeasure`: the divergences agree.
* `isRDP_iff_renyiDiv_toMeasure_le`: Rényi DP of a finite mechanism is the measure-level bound.
-/

@[expose] public section

open MeasureTheory MathlibExt.InformationTheory
open scoped ENNReal

namespace CSLibExt.Privacy.RenyiDifferentialPrivacy

/-- On a space with measurable singletons, `Support P Q` holds exactly when `P.toMeasure` is
absolutely continuous with respect to `Q.toMeasure`. -/
theorem support_iff_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : PMF Ω) :
    Support P Q ↔ P.toMeasure ≪ Q.toMeasure := by
  rw [PMF.toMeasure_absolutelyContinuous_iff]
  constructor
  · intro hs w hw
    rw [PMF.mem_support_iff]
    exact hs w ((PMF.mem_support_iff P w).mp hw)
  · intro hs w hw
    exact (PMF.mem_support_iff Q w).mp (hs ((PMF.mem_support_iff P w).mpr hw))
private theorem one_le_renyiMomentReal_of_support {Ω : Type*} [Fintype Ω] {P Q : PMF Ω}
    {α : ℝ} (hs : Support P Q) (hα : 1 < α) : 1 ≤ renyiMomentReal P Q α := by
  have h := one_le_renyiMoment P Q hα hs
  rw [renyiMoment_of_support hs hα, ← EReal.coe_one, EReal.coe_le_coe_iff] at h
  exact h
/-- One term of the moment, as an equality in `ℝ≥0∞` with `ENNReal.ofReal` on the real
quotient: `(∂P/∂Q) w ^ α * Q w = ENNReal.ofReal (P w ^ α / Q w ^ (α - 1))`. -/
private theorem rnDeriv_rpow_mul_eq_ofReal {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P Q : PMF Ω} {α : ℝ} (hs : Support P Q) (hα : 1 < α)
    (w : Ω) :
    P.toMeasure.rnDeriv Q.toMeasure w ^ α * Q w =
      ENNReal.ofReal ((P w).toReal ^ α / (Q w).toReal ^ (α - 1)) := by
  have hα0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hα))
  by_cases hQ : Q w = 0
  · have hP : P w = 0 := by
      by_contra hne
      exact (hs w hne) hQ
    rw [hQ, hP, mul_zero]
    simp [hα0]
  · have hQr : (Q w).toReal ≠ 0 := by
      intro h0
      rw [ENNReal.toReal_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hQ h0
      · exact (Q.apply_ne_top w) h0
    have hQpos : 0 < (Q w).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hQr)
    have hPnn : 0 ≤ (P w).toReal := ENNReal.toReal_nonneg
    have hP : P w = ENNReal.ofReal (P w).toReal :=
      (ENNReal.ofReal_toReal (P.apply_ne_top w)).symm
    have hQ' : Q w = ENNReal.ofReal (Q w).toReal :=
      (ENNReal.ofReal_toReal (Q.apply_ne_top w)).symm
    have hdiv : ((P w).toReal / (Q w).toReal) ^ α * (Q w).toReal
        = (P w).toReal ^ α / (Q w).toReal ^ (α - 1) := by
      rw [Real.div_rpow hPnn ENNReal.toReal_nonneg α,
        Real.rpow_sub_one hQpos.ne' α, div_div_eq_mul_div, div_mul_eq_mul_div]
    conv_lhs => rw [PMF.rnDeriv_toMeasure_apply P Q hQ, hP, hQ']
    rw [← hdiv, ENNReal.ofReal_mul
      (Real.rpow_nonneg (div_nonneg hPnn ENNReal.toReal_nonneg) α)]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hPnn ENNReal.toReal_nonneg)
      (le_of_lt (lt_trans zero_lt_one hα)), ENNReal.ofReal_div_of_pos hQpos]
/-- **Moment bridge.** On a finite type with measurable singletons, on support and above
order `1`, the measure-level Rényi moment of the PMF measures is the finite real moment
`∑ w, P w ^ α / Q w ^ (α - 1)` (a shared zero contributes `0`). -/
theorem renyiMoment_toMeasure_of_support {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P Q : PMF Ω} {α : ℝ} (hs : Support P Q) (hα : 1 < α) :
    RenyiDivergence.renyiMoment P.toMeasure Q.toMeasure α =
      ENNReal.ofReal (renyiMomentReal P Q α) := by
  have hnn : ∀ w ∈ Finset.univ,
      0 ≤ (P w).toReal ^ α / (Q w).toReal ^ (α - 1) :=
    fun w _ => div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [RenyiDivergence.renyiMoment_of_ac ((support_iff_absolutelyContinuous P Q).mp hs) hα,
    lintegral_fintype]
  unfold renyiMomentReal
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Q.toMeasure_apply_singleton w (measurableSet_singleton w)]
  exact rnDeriv_rpow_mul_eq_ofReal hs hα w
/-- **Moment bridge, at every real order.** On a finite type with measurable singletons, the
measure-level Rényi moment of the PMF measures, as an extended real, is `renyiMoment P Q α`
for every real `α`; both are `⊤` off support and at orders `α ≤ 1`. -/
theorem coe_renyiMoment_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : PMF Ω) (α : ℝ) :
    (RenyiDivergence.renyiMoment P.toMeasure Q.toMeasure α : EReal) = renyiMoment P Q α := by
  by_cases hα : 1 < α
  · by_cases hs : Support P Q
    · rw [renyiMoment_toMeasure_of_support hs hα, renyiMoment_of_support hs hα,
        EReal.coe_ennreal_ofReal]
      have hr0 : (0 : EReal) ≤ (renyiMomentReal P Q α : EReal) :=
        EReal.coe_le_coe_iff.mpr
          (le_trans zero_le_one (one_le_renyiMomentReal_of_support hs hα))
      exact max_eq_left hr0
    · rw [RenyiDivergence.renyiMoment_of_not_ac
        (fun h => hs ((support_iff_absolutelyContinuous P Q).mpr h)),
        renyiMoment_of_not_support hs, EReal.coe_ennreal_top]
  · rw [RenyiDivergence.renyiMoment_of_le_one (le_of_not_gt hα),
      renyiMoment_of_le_one (le_of_not_gt hα), EReal.coe_ennreal_top]
/-- **Divergence bridge.** At every real order `α`, on a finite type with measurable
singletons, the measure-level Rényi divergence of the PMF measures is `renyiDiv P Q α`: both
are `⊤` off support and at orders `α ≤ 1`, and otherwise
`log (∑ w, P w ^ α / Q w ^ (α - 1)) / (α - 1)` (a shared zero contributes `0`). -/
theorem renyiDiv_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P Q : PMF Ω) (α : ℝ) :
    RenyiDivergence.renyiDiv P.toMeasure Q.toMeasure α = renyiDiv P Q α := by
  by_cases hα : 1 < α
  · by_cases hs : Support P Q
    · have hr : 0 < renyiMomentReal P Q α :=
        lt_of_lt_of_le zero_lt_one (one_le_renyiMomentReal_of_support hs hα)
      rw [RenyiDivergence.renyiDiv_eq_of_renyiMoment_eq_ofReal hα hr
        (renyiMoment_toMeasure_of_support hs hα), renyiDiv_of_support hs hα]
      unfold renyiDivReal
      congr 1
      ring
    · rw [RenyiDivergence.renyiDiv_of_not_ac
        (fun h => hs ((support_iff_absolutelyContinuous P Q).mpr h)),
        renyiDiv_of_not_support hs]
  · rw [RenyiDivergence.renyiDiv_of_le_one (le_of_not_gt hα),
      renyiDiv_of_le_one (le_of_not_gt hα)]
/-- **Rényi DP as a measure-level bound.** A mechanism whose output type is finite with
measurable singletons is `(α, ε)`-Rényi DP, for real `α` and `ε`, exactly when `0 ≤ ε`,
`1 < α`, and every ordered adjacent pair has measure-level Rényi divergence at most `ε`
between the output laws; the support condition of `IsRDP` follows from the bound. -/
theorem isRDP_iff_renyiDiv_toMeasure_le {Database Output : Type*} [Fintype Output]
    [MeasurableSpace Output] [MeasurableSingletonClass Output] {M : Database → PMF Output}
    {adj : Database → Database → Prop} {α ε : ℝ} :
    IsRDP M adj α ε ↔ 0 ≤ ε ∧ 1 < α ∧ ∀ d d', adj d d' →
      RenyiDivergence.renyiDiv (M d).toMeasure (M d').toMeasure α ≤ (ε : EReal) := by
  constructor
  · intro h
    obtain ⟨hε, hα, h⟩ := h
    refine ⟨hε, hα, fun d d' hadj => ?_⟩
    obtain ⟨hs, hle⟩ := h d d' hadj
    rw [renyiDiv_toMeasure]
    exact hle
  · intro h
    obtain ⟨hε, hα, h⟩ := h
    refine ⟨hε, hα, fun d d' hadj => ?_⟩
    by_cases hs : Support (M d) (M d')
    · refine ⟨hs, ?_⟩
      rw [← renyiDiv_toMeasure]
      exact h d d' hadj
    · exfalso
      have htop : RenyiDivergence.renyiDiv (M d).toMeasure (M d').toMeasure α = ⊤ := by
        rw [renyiDiv_toMeasure, renyiDiv_of_not_support hs]
      exact not_le_of_gt (EReal.coe_lt_top ε) (htop ▸ h d d' hadj)
end CSLibExt.Privacy.RenyiDifferentialPrivacy
