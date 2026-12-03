/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteFamilySums
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.TwoValued

/-! # Normalization of a repeated fair coin -/

open MeasureTheory ProbabilityTheory Finset ProbabilityTheory.FiniteFamily

namespace MathlibExtTest.Probability.FiniteFamilySums

private noncomputable def fair := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩
private def coin (b : Bool) : ℝ := if b then 1 else 0

/-- A constant family has zero sum of marginal variances, including the empty family. -/
public theorem constant_family_sumVariance {n : ℕ} (p : Measure Bool) [IsProbabilityMeasure p] :
    sumVariance p (fun _ : Fin n => (fun _ : Bool => (1 : ℝ))) = 0 := by
  simp only [sumVariance, variance_eq_integral (aemeasurable_const (b := (1 : ℝ))), integral_const,
    probReal_univ, one_smul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]

private theorem var_coin : variance coin fair = 1 / 4 := by
  let _ : IsProbabilityMeasure fair := by unfold fair; infer_instance
  rw [variance_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ .of_discrete (by simp [coin]) (by simp [coin]),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]
  norm_num

private theorem mean_coin : (∫ b, coin b ∂fair) = 1 / 2 := by
  rw [integral_of_ae_eq_zero_or_one (measurable_of_countable coin).aemeasurable
    (Filter.Eventually.of_forall fun b => by cases b <;> simp [coin])]
  unfold fair
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp [coin]) (by simp [coin])]

-- Three copies of a single fair coin: Ω = 3/4 but the count's actual variance is 9/4.
example : sumVariance fair (fun _ : Fin 3 => coin) = 3 / 4 ∧
    variance (fun b => ∑ _ : Fin 3, coin b) fair = 9 / 4 := by
  constructor
  · norm_num [sumVariance, var_coin]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [variance_const_mul, var_coin]; norm_num

-- Center all three summands, not just once; divide by the marginal, not the total, deviation.
example : normalizedCenteredSum fair (fun _ : Fin 3 => coin) true = (3 / 2) / √(3 / 4) := by
  norm_num [normalizedCenteredSum, centered, mean_coin, sumVariance, var_coin,
    show coin true = 1 by rfl]

end MathlibExtTest.Probability.FiniteFamilySums
