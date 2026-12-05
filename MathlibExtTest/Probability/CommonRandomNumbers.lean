/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.CommonRandomNumbers

/-! # Paired and independent differences of fair-bit sample means -/

noncomputable section

open MeasureTheory ProbabilityTheory MathlibExt.Probability

namespace CommonRandomNumbersTest

private def coin : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private def bit (b : Bool) : ℝ := if b then 1 else 0

private def draws : Measure (Fin 2 → Bool) := Measure.pi fun _ ↦ coin

private instance : IsProbabilityMeasure draws := by unfold draws; infer_instance

private def paired (g : Bool → ℝ) (s : Fin 2 → Bool) : ℝ :=
  (∑ i, (bit (s i) - g (s i))) / 2

private def separate (g : Bool → ℝ) (s : (Fin 2 → Bool) × (Fin 2 → Bool)) : ℝ :=
  (∑ i, bit (s.1 i)) / 2 - (∑ i, g (s.2 i)) / 2

private lemma integral_coin (h : Bool → ℝ) : coin[h] = (h true + h false) / 2 := by
  simp only [coin, integral_bernoulliMeasure, smul_eq_mul]
  norm_num
  ring

private lemma integral_draws (h : (Fin 2 → Bool) → ℝ) :
    draws[h] = (h ![true, true] + h ![true, false] + h ![false, true] + h ![false, false]) / 4 := by
  let e : (Fin 2 → Bool) ≃ᵐ Bool × Bool := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e draws (coin.prod coin) := measurePreserving_finTwoArrow coin
  have hprod : Integrable (fun p ↦ h (e.symm p)) (coin.prod coin) :=
    (MemLp.of_discrete : MemLp (fun p ↦ h (e.symm p)) 2 (coin.prod coin)).integrable one_le_two
  rw [← he.symm.integral_comp' h, integral_prod _ hprod]
  simp only [integral_coin]
  change ((h ![true, true] + h ![true, false]) / 2 +
    (h ![false, true] + h ![false, false]) / 2) / 2 = _
  ring

private lemma integral_separate (h : (Fin 2 → Bool) × (Fin 2 → Bool) → ℝ) :
    (draws.prod draws)[h] = draws[fun s ↦ draws[fun t ↦ h (s, t)]] :=
  integral_prod h ((MemLp.of_discrete : MemLp h 2 (draws.prod draws)).integrable one_le_two)

-- Positive covariance: the paired estimator cancels exactly. With independent
-- samples the two sums each take 0, 1, 1, 2 over their four equiprobable outcomes.
private lemma paired_same : Var[paired bit; draws] = 0 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_draws, integral_draws]
  norm_num [paired, Pi.pow_apply]

private lemma separate_same : Var[separate bit; draws.prod draws] = 1 / 4 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_separate, integral_separate]
  simp only [integral_draws, Pi.pow_apply, separate, Fin.sum_univ_two]
  norm_num [bit]

-- Negative covariance: the paired estimator takes 1, 0, 0, -1. The second
-- independent block still has the same four sum values, in reverse order.
private lemma paired_opposite : Var[paired (fun b ↦ 1 - bit b); draws] = 1 / 2 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_draws, integral_draws]
  simp only [paired, Pi.pow_apply, Fin.sum_univ_two]
  norm_num [bit]

private lemma separate_opposite :
    Var[separate (fun b ↦ 1 - bit b); draws.prod draws] = 1 / 4 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_separate, integral_separate]
  simp only [integral_draws, Pi.pow_apply, separate, Fin.sum_univ_two]
  norm_num [bit]

-- Zero covariance is the tie case, even though the first observable is not constant.
private lemma paired_constant : Var[paired (fun _ ↦ 3); draws] = 1 / 8 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_draws, integral_draws]
  simp only [paired, Pi.pow_apply, Fin.sum_univ_two]
  norm_num [bit]

private lemma separate_constant : Var[separate (fun _ ↦ 3); draws.prod draws] = 1 / 8 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_separate, integral_separate]
  simp only [integral_draws, Pi.pow_apply, separate, Fin.sum_univ_two]
  norm_num [bit]

private lemma var_bit : Var[bit; coin] = 1 / 4 := by
  rw [variance_eq_sub MemLp.of_discrete, integral_coin, integral_coin]
  norm_num [Pi.pow_apply, bit]

private lemma cov_bit (g : Bool → ℝ) : cov[bit, g; coin] = (g true - g false) / 4 := by
  rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete,
    integral_coin, integral_coin, integral_coin]
  norm_num [Pi.mul_apply, bit]
  ring

-- Check both public formulas and the weak comparison against the independently
-- enumerated variances and covariances in all three sign cases.
example :
    Var[paired bit; draws] = (Var[bit; coin] + Var[bit; coin] - 2 * cov[bit, bit; coin]) / 2 ∧
    Var[separate bit; draws.prod draws] = (Var[bit; coin] + Var[bit; coin]) / 2 ∧
    Var[paired bit; draws] < Var[separate bit; draws.prod draws] ∧
    Var[separate (fun b ↦ 1 - bit b); draws.prod draws] < Var[paired (fun b ↦ 1 - bit b); draws] ∧
    cov[bit, fun b ↦ 1 - bit b; coin] = -1 / 4 ∧
    Var[paired (fun _ ↦ 3); draws] = Var[separate (fun _ ↦ 3); draws.prod draws] ∧
    cov[bit, fun _ ↦ 3; coin] = 0 := by
  rw [paired_same, separate_same, var_bit, cov_bit, separate_opposite, paired_opposite,
    paired_constant, separate_constant, cov_bit, cov_bit]
  norm_num [bit]

-- Client: exercise the public comparison for all three covariance signs at n = 2.
example :
    Var[paired bit; draws] ≤ Var[separate bit; draws.prod draws] ∧
    (¬ Var[paired (fun b ↦ 1 - bit b); draws] ≤
      Var[separate (fun b ↦ 1 - bit b); draws.prod draws]) ∧
    Var[paired (fun _ ↦ 3); draws] ≤ Var[separate (fun _ ↦ 3); draws.prod draws] := by
  have compare (g : Bool → ℝ) :
      Var[paired g; draws] ≤ Var[separate g; draws.prod draws] ↔ 0 ≤ cov[bit, g; coin] :=
    (variance_common_random_numbers_comparison (μ := coin) (f := bit) (g := g)
      MemLp.of_discrete MemLp.of_discrete (by decide : 0 < 2)).2.2
  rw [compare bit, compare (fun b ↦ 1 - bit b), compare (fun _ ↦ 3)]
  simp only [cov_bit]
  norm_num [bit]

-- Client: specialize the page theorem's variance comparison to two independent draws and a
-- constant second observable. The comparison includes equality when the covariance vanishes.
example : Var[paired (fun _ ↦ 3); draws] ≤ Var[separate (fun _ ↦ 3); draws.prod draws] := by
  have h := variance_common_random_numbers.{0, 0, 0}.1 (μ := coin) (f := bit) (g := fun _ ↦ 3)
    MemLp.of_discrete MemLp.of_discrete (by decide : 0 < 2)
  apply h.2.2.mpr
  rw [cov_bit]
  norm_num

-- At the smallest allowed sample size the shared-bit variance is still zero,
-- while the independent difference is -1, 0, 0, 1 (variance 1/2).
example :
    Var[fun s : Fin 1 → Bool ↦ (∑ i, (bit (s i) - bit (s i))) / 1;
      Measure.pi (fun _ : Fin 1 ↦ coin)] = 0 ∧
    Var[fun s : (Fin 1 → Bool) × (Fin 1 → Bool) ↦
        (∑ i, bit (s.1 i)) / 1 - (∑ i, bit (s.2 i)) / 1;
      (Measure.pi (fun _ : Fin 1 ↦ coin)).prod (Measure.pi (fun _ : Fin 1 ↦ coin))] = 1 / 2 := by
  have h := variance_common_random_numbers.{0, 0, 0}.1 (μ := coin) (f := bit) (g := bit)
    MemLp.of_discrete MemLp.of_discrete (by decide : 0 < 1)
  dsimp only at h
  simp only [Nat.cast_one] at h
  rw [h.1, h.2.1, var_bit, cov_bit]
  norm_num [bit]

-- The monotonicity example is not restricted to identical observations: the
-- covariance of a fair bit and twice that bit is 1/2 by direct enumeration.
example : cov[bit, fun b ↦ 2 * bit b; coin] = 1 / 2 ∧
    cov[fun b ↦ -bit b, fun b ↦ -(2 * bit b); coin] = 1 / 2 := by
  rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg, cov_bit]
  norm_num [bit]

example : 0 ≤ cov[fun b ↦ -bit b, fun b ↦ -(2 * bit b); coin] :=
  variance_common_random_numbers.{0, 0, 0}.2 (U := bit) (f := fun x ↦ -x) (g := fun x ↦ -(2 * x))
    (.inr ⟨fun _ _ h ↦ neg_le_neg h,
      fun _ _ h ↦ neg_le_neg (mul_le_mul_of_nonneg_left h (by norm_num))⟩)
    MemLp.of_discrete MemLp.of_discrete

end CommonRandomNumbersTest
