/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RenyiDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Rényi divergence of probability mass functions

For real order `α > 1`, evaluate the measure-level moment of two probability mass functions on
a measurable space with measurable singletons. Each support is countable; the space need not be.
The sum takes values in the extended nonnegative reals, so it need not be finite even when
both laws have full support. An atom charged only by the first law contributes infinity;
a common null atom contributes zero.

Rényi, *On Measures of Entropy and Information* (1961), §3, eq. (3.3), gives the finite
formula in bits for positive reference masses. Mironov, *Rényi Differential Privacy* (2017),
§III, Definition 3, gives the natural-log formula under the reference law. For the
extended-value conventions see van Erven and Harremoës,
*Rényi Divergence and Kullback–Leibler Divergence* (2014), §II.A, Definition 2 and the
discussion after Remark 1, eqs. (11)–(12):
restricting the sum to the support of the second law is valid under absolute continuity,
but may lose an infinite term otherwise.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.InformationTheory.RenyiDivergence

private lemma weighted_ratio_rpow (p q : ℝ≥0∞) {α : ℝ} (hα : 1 < α)
    (hq : q ≠ 0) (hq' : q ≠ ∞) :
    (p / q) ^ α * q = p * (p / q) ^ (α - 1) := by
  have h : (p / q) ^ α = (p / q) ^ (α - 1) * (p / q) := by
    conv_lhs => rw [← sub_add_cancel α 1, ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hα.le)
      zero_le_one, ENNReal.rpow_one]
  rw [h, mul_assoc, ENNReal.div_mul_cancel hq hq', mul_comm]

private lemma ratioTerm_support_subset {X : Type*} {p q : PMF X} (hs : p.support ⊆ q.support)
    (α : ℝ) : Function.support (fun x => p x * (p x / q x) ^ (α - 1)) ⊆ q.support := by
  intro x hx
  exact hs ((p.mem_support_iff x).mpr fun hp => hx (by simp [hp]))

/-- **Rényi moment as a sum over the whole space.** Let `p, q` be PMFs on a measurable
space `X` with measurable singletons. For real `1 < α`, in `ℝ≥0∞`,
`renyiMoment p.toMeasure q.toMeasure α = ∑' x, p x * (p x / q x) ^ (α - 1)` over all `x : X`.
A point with `p x ≠ 0` and `q x = 0` contributes infinity; a point with `p x = 0` contributes
zero. Neither countability of `X` nor support inclusion is required.

Source: Rényi, §3, (3.3), for finite positive-reference sums; van Erven–Harremoës, §II.A,
Definition 2, for extended values. The PMF identity in this form is derived here. -/
theorem renyiMoment_toMeasure_eq_tsum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) {α : ℝ} (hα : 1 < α) :
    renyiMoment p.toMeasure q.toMeasure α = ∑' x, p x * (p x / q x) ^ (α - 1) := by
  by_cases hs : p.support ⊆ q.support
  · rw [renyiMoment_of_ac (PMF.toMeasure_absolutelyContinuous_iff.mpr hs) hα,
      ← tsum_subtype_eq_of_support_subset (ratioTerm_support_subset hs α)]
    calc
      _ = ∫⁻ x in q.support, (p.toMeasure.rnDeriv q.toMeasure x) ^ α ∂q.toMeasure := by
        rw [q.restrict_toMeasure_support]
      _ = ∑' x : q.support, (p.toMeasure.rnDeriv q.toMeasure x) ^ α * q.toMeasure {↑x} := by
        apply lintegral_countable
        exact q.support_countable
      _ = _ := by
        refine tsum_congr fun x => ?_
        have hq := (q.mem_support_iff x).mp x.property
        rw [q.toMeasure_apply_singleton x (measurableSet_singleton (x : X)),
          PMF.rnDeriv_toMeasure_apply p q hq, weighted_ratio_rpow _ _ hα hq (q.apply_ne_top x)]
  · rw [renyiMoment_of_not_ac (fun h => hs (PMF.toMeasure_absolutelyContinuous_iff.mp h))]
    obtain ⟨x, hp, hq⟩ := Set.not_subset.mp hs
    have hp' := (p.mem_support_iff x).mp hp
    have hq' : q x = 0 := not_ne_iff.mp (fun h => hq ((q.mem_support_iff x).mpr h))
    have ht : p x * (p x / q x) ^ (α - 1) = ∞ := by
      rw [hq', ENNReal.div_zero hp', ENNReal.top_rpow_of_pos (sub_pos.mpr hα),
        ENNReal.mul_top hp']
    exact top_unique (ht ▸ le_tsum (fun y => p y * (p y / q y) ^ (α - 1)) x) |>.symm

/-- **Rényi moment on the reference support.** Let `p, q` be PMFs on a measurable space
`X` with measurable singletons, let `α` be real with `1 < α`, and assume `p.support ⊆ q.support`.
Then `renyiMoment p.toMeasure q.toMeasure α = ∑' x : q.support, p x ^ α / q x ^ (α - 1)`
in `ℝ≥0∞`. Only points of positive reference mass are summed.

Source: van Erven–Harremoës, §II.A, discussion after Remark 1, (11)–(12), for the support
caveat; the equality for PMFs under support inclusion is derived here. -/
theorem renyiMoment_toMeasure_eq_tsum_support {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hs : p.support ⊆ q.support) {α : ℝ}
    (hα : 1 < α) : renyiMoment p.toMeasure q.toMeasure α =
      ∑' x : q.support, p x ^ α / q x ^ (α - 1) := by
  rw [renyiMoment_toMeasure_eq_tsum p q hα,
    ← tsum_subtype_eq_of_support_subset (ratioTerm_support_subset hs α)]
  refine tsum_congr fun x => ?_
  have hq := (q.mem_support_iff x).mp x.property
  rw [← weighted_ratio_rpow _ _ hα hq (q.apply_ne_top x)]
  calc
    (p x / q x) ^ α * q x = p x ^ α * (q x ^ (-α) * q x ^ (1 : ℝ)) := by
      rw [ENNReal.rpow_one, ENNReal.rpow_neg, ENNReal.div_rpow_of_nonneg _ _ (by linarith),
        div_eq_mul_inv, mul_assoc]
    _ = _ := by
      rw [← ENNReal.rpow_add _ _ hq (q.apply_ne_top x), show -α + 1 = -(α - 1) by ring,
        ENNReal.rpow_neg, div_eq_mul_inv]

/-- **Rényi divergence as the logarithm of an atomic sum.** Let `p, q` be PMFs on a
measurable space `X` with measurable singletons, and let `α` be real with `1 < α`. In `EReal`,
`renyiDiv p.toMeasure q.toMeasure α = (α - 1)⁻¹ * ENNReal.log (∑' x, p x * (p x / q x) ^ (α - 1))`,
with the sum over all `x : X`, the reciprocal taken in `ℝ`, and the natural logarithm extended
to zero and infinity. No summability or support inclusion is assumed.

Source: Mironov, §III, Definition 3, for the natural-log normalization; the extended PMF sum is
derived here with the conventions of van Erven–Harremoës, §II.A, Definition 2. -/
theorem renyiDiv_toMeasure_eq_log_tsum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) {α : ℝ} (hα : 1 < α) :
    renyiDiv p.toMeasure q.toMeasure α = (((α - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∑' x, p x * (p x / q x) ^ (α - 1)) := by
  rw [renyiDiv_of_one_lt hα, renyiMoment_toMeasure_eq_tsum p q hα]

end MathlibExt.InformationTheory.RenyiDivergence
