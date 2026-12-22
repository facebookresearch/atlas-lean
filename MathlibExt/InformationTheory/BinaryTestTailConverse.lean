/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace InformationTheory

open MeasureTheory Set

private theorem test_tail {A : Type*} [MeasurableSpace A] (μ : Measure A) {p q t : A → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (mp : Measurable p) (mq : Measurable q)
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, 0 ≤ q x) (mt : Measurable t) (ht : ∀ x, t x ∈ Icc 0 1)
    {γ : ℝ} (hγ : 0 < γ) :
    (∫ x, p x * t x ∂μ) - γ * (∫ x, q x * t x ∂μ) ≤ ∫ x in {x | γ*q x < p x}, p x ∂μ := by
  classical
  have hb : ∀ᵐ x ∂μ, ‖t x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ht x).1]; exact (ht x).2
  have hs : MeasurableSet {x | γ*q x < p x} := measurableSet_lt (measurable_const.mul mq) mp
  rw [← integral_const_mul, ← integral_sub (hp.mul_bdd mt.aestronglyMeasurable hb)
    ((hq.mul_bdd mt.aestronglyMeasurable hb).const_mul _), ← integral_indicator hs]
  apply integral_mono ((hp.mul_bdd mt.aestronglyMeasurable hb).sub
    ((hq.mul_bdd mt.aestronglyMeasurable hb).const_mul _)) (hp.indicator hs)
  intro x
  by_cases h : γ*q x < p x
  · rw [indicator_of_mem h]
    exact (sub_le_self _ (mul_nonneg hγ.le (mul_nonneg (h1 x) (ht x).1))).trans
      (mul_le_of_le_one_right (h0 x) (ht x).2)
  · rw [indicator_of_notMem h]
    change p x * t x - γ * (q x * t x) ≤ 0
    rw [sub_nonpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h) (ht x).1

/-- **Strong converse for binary hypothesis testing.** Write two probability laws as densities
$p,q$ relative to a common measure. For one randomized test with acceptance probabilities
$\alpha,\beta$ and every $\gamma>0$, $\alpha-\gamma\beta\le P\{p>\gamma q\}$ and
$\beta-\alpha/\gamma\le Q\{p<\gamma q\}$. Strict thresholds exclude ties; a singular atom
with just one positive density is retained on the appropriate side.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §14.3, Lemma 14.9 and Theorem 14.10, p. 283, (14.9)–(14.10).
The source states the result for probabilities; the unnormalized form is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_test_likelihood_tail_converse {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (p q t : A → ℝ) (hp : Integrable p μ) (hq : Integrable q μ) (mp : Measurable p)
    (mq : Measurable q) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, 0 ≤ q x) (mt : Measurable t)
    (ht : ∀ x, t x ∈ Icc 0 1) {γ : ℝ} (hγ : 0 < γ) :
    let α := ∫ x, p x * t x ∂μ
    let β := ∫ x, q x * t x ∂μ
    α - γ * β ≤ ∫ x in {x | γ*q x < p x}, p x ∂μ ∧
    β - α / γ ≤ ∫ x in {x | p x < γ*q x}, q x ∂μ := by
  refine ⟨test_tail μ hp hq mp mq h0 h1 mt ht hγ, ?_⟩
  have hh := test_tail μ hq hp mq mp h1 h0 mt ht (inv_pos.mpr hγ)
  simpa only [inv_mul_eq_div, div_lt_iff₀ hγ, mul_comm (q _)] using hh

end InformationTheory
