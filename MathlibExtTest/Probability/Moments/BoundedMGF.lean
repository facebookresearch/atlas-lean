/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Moments.BoundedMGF
import Mathlib.Probability.Distributions.Bernoulli

/-! Tests of the bounded MGF estimates on fair Bernoulli variables. -/

open MeasureTheory ProbabilityTheory

namespace MathlibExtTest

private def coin (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def coinLaw : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

private lemma measurable_coin : Measurable coin := measurable_of_finite _

private lemma coin_bounds (b : Bool) : 0 ≤ coin b ∧ coin b ≤ 1 := by
  cases b <;> norm_num [coin]

private lemma integral_coin : (∫ b, coin b ∂coinLaw) = 1 / 2 := by
  rw [coinLaw, integral_bernoulliMeasure]
  norm_num [coin, smul_eq_mul]

/-- The single-variable bound applies at `t = -1` to a fair Bernoulli variable scaled to `{0, 2}`. -/
theorem fair_coin_mgf_neg_one_le :
    mgf (fun b => 2 * coin b) coinLaw (-1) ≤ Real.exp ((Real.exp (-2) - 1) / 2) := by
  have hmean : (∫ b, 2 * coin b ∂coinLaw) = 1 := by
    rw [integral_const_mul, integral_coin]
    norm_num
  have hb (b : Bool) : 0 ≤ 2 * coin b ∧ 2 * coin b ≤ 2 := by
    obtain ⟨h0, h1⟩ := coin_bounds b
    constructor <;> linarith
  simpa only [hmean, mul_one, show (-1 : ℝ) * 2 = -2 by norm_num] using
    mgf_le_exp_of_nonneg_of_le (μ := coinLaw) (measurable_coin.const_mul 2)
      (t := -1) (M := 2) (by norm_num) hb

/-- The sum of two independent fair Bernoulli variables satisfies the bound with total mean 1. -/
theorem two_fair_coins_mgf_one_le :
    mgf (fun ω : Fin 2 → Bool => ∑ i, coin (ω i)) (Measure.pi fun _ => coinLaw) 1 ≤
      Real.exp (Real.exp 1 - 1) := by
  have hindep : iIndepFun (fun i (ω : Fin 2 → Bool) => coin (ω i))
      (Measure.pi fun _ => coinLaw) :=
    iIndepFun_pi (X := fun _ => coin) (fun _ => measurable_coin.aemeasurable)
  have hmean (i : Fin 2) :
      (∫ ω : Fin 2 → Bool, coin (ω i) ∂(Measure.pi fun _ => coinLaw)) = 1 / 2 := by
    have heval := measurePreserving_eval (μ := fun _ : Fin 2 => coinLaw) i
    rw [← integral_map heval.measurable.aemeasurable measurable_coin.aestronglyMeasurable,
      heval.map_eq, integral_coin]
  have hq : (∑ i : Fin 2, ∫ ω : Fin 2 → Bool, coin (ω i) ∂(Measure.pi fun _ => coinLaw)) ≤ 1 := by
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simpa only [mul_one, div_one] using
    hindep.mgf_sum_le_exp_of_nonneg_of_le
      (fun i => measurable_coin.comp (measurable_pi_apply i)) Finset.univ
      (t := 1) (M := 1) zero_lt_one zero_le_one (fun i ω => coin_bounds (ω i)) hq

/-- At negative t, using a mean upper bound of 1 for an empty sum makes the bound false. -/
theorem empty_sum_mgf_neg_one_counterexample :
    ¬ mgf (fun ω : Bool => ∑ _i ∈ (∅ : Finset Unit), coin ω) coinLaw (-1) ≤
      Real.exp (Real.exp (-1) - 1) := by
  simp only [Finset.sum_empty, mgf_const, mul_zero, Real.exp_zero, not_le]
  have h : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact Real.exp_lt_one_iff.mpr (sub_neg.mpr h)

end MathlibExtTest
