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
# Rényi divergence of countable probability laws

For real order `α > 1`, evaluate the measure-level moment on the atoms of two countable laws.
The sum takes values in the extended nonnegative reals, so it need not be finite even when
both laws have full support. An atom charged only by the first law contributes infinity;
a common null atom contributes zero.

Rényi, *On Measures of Entropy and Information* (1961), §3, eq. (3.3), gives the finite
formula in bits for positive reference masses. Mironov, *Rényi Differential Privacy* (2017),
§III, Definition 3, gives the natural-log formula under the reference law. For the
extended-value conventions see van Erven and Harremoës,
*Rényi Divergence and Kullback–Leibler Divergence* (2014), §II.A, Definition 2 and Remark 1:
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

/-- **Countable Rényi moment.** The moment of the measures induced by `p` and `q` is the sum of
`p x * (p x / q x) ^ (α - 1)` over all atoms, for `1 < α`. The extended nonnegative sum
keeps both infinite series and infinite terms: `p x > 0 = q x` gives infinity, whereas
`p x = 0` gives zero regardless of `q x`. -/
theorem renyiMoment_toMeasure_eq_tsum {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) {α : ℝ} (hα : 1 < α) :
    renyiMoment p.toMeasure q.toMeasure α = ∑' x, p x * (p x / q x) ^ (α - 1) := by
  by_cases hs : p.support ⊆ q.support
  · rw [renyiMoment_of_ac (PMF.toMeasure_absolutelyContinuous_iff.mpr hs) hα,
      lintegral_countable']
    refine tsum_congr fun x => ?_
    rw [q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    by_cases hq : q x = 0
    · have hp : p x = 0 := by
        by_contra hp
        exact (hs (p.mem_support_iff x |>.mpr hp) : x ∈ q.support) hq
      simp [hp, hq]
    · rw [PMF.rnDeriv_toMeasure_apply p q hq, weighted_ratio_rpow _ _ hα hq (q.apply_ne_top x)]
  · rw [renyiMoment_of_not_ac (fun h => hs (PMF.toMeasure_absolutelyContinuous_iff.mp h))]
    obtain ⟨x, hp, hq⟩ := Set.not_subset.mp hs
    have hp' := (p.mem_support_iff x).mp hp
    have hq' : q x = 0 := not_ne_iff.mp (fun h => hq ((q.mem_support_iff x).mpr h))
    have ht : p x * (p x / q x) ^ (α - 1) = ∞ := by
      rw [hq', ENNReal.div_zero hp', ENNReal.top_rpow_of_pos (sub_pos.mpr hα),
        ENNReal.mul_top hp']
    exact top_unique (ht ▸ le_tsum (fun y => p y * (p y / q y) ^ (α - 1)) x) |>.symm

/-- **Sum on the reference support.** If every atom charged by `p` is charged by `q`, the
moment is the sum of `p x ^ α / q x ^ (α - 1)` on the support of `q`. This support condition
cannot be omitted: the restricted sum would discard a positive numerator over zero. -/
theorem renyiMoment_toMeasure_eq_tsum_support {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hs : p.support ⊆ q.support) {α : ℝ}
    (hα : 1 < α) : renyiMoment p.toMeasure q.toMeasure α =
      ∑' x : q.support, p x ^ α / q x ^ (α - 1) := by
  rw [renyiMoment_toMeasure_eq_tsum p q hα]
  have hsub : Function.support (fun x => p x * (p x / q x) ^ (α - 1)) ⊆ q.support := by
    intro x hx
    apply hs
    exact (p.mem_support_iff x).mpr fun hp => hx (by simp [hp])
  rw [← tsum_subtype_eq_of_support_subset hsub]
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

/-- **Countable Rényi divergence in nats.** For real `α > 1`, the divergence is the extended
logarithm of the atomic moment divided by `α - 1`, with no summability or support assumption. -/
theorem renyiDiv_toMeasure_eq_log_tsum {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) {α : ℝ} (hα : 1 < α) :
    renyiDiv p.toMeasure q.toMeasure α = (((α - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∑' x, p x * (p x / q x) ^ (α - 1)) := by
  rw [renyiDiv_of_one_lt hα, renyiMoment_toMeasure_eq_tsum p q hα]

end MathlibExt.InformationTheory.RenyiDivergence
