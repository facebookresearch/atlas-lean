/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Moments.WeightedSumVariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Tests for the variance of a weighted sum of pairwise independent random variables

The coordinates of a product of standard Gaussian laws are independent standard Gaussian random
variables, so the variance of `∑ i, a i * ω i` is `∑ i, a i ^ 2`; for two coordinates with the
weights `3` and `4` it is `25`.
-/

namespace MathlibExtTest.Probability.Moments.WeightedSumVariance

open MeasureTheory ProbabilityTheory

-- The product of standard Gaussian laws on `ι → ℝ`.
noncomputable def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance {ι : Type*} [Fintype ι] : IsProbabilityMeasure (stdGaussianPi ι) := by
  unfold stdGaussianPi
  infer_instance

theorem variance_coordinate {ι : Type*} [Fintype ι] (i : ι) :
    Var[fun ω : ι → ℝ => ω i; stdGaussianPi ι] = 1 := by
  have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).variance_fun_comp
    (f := id) measurable_id.aemeasurable
  simp only [id, Function.eval] at h
  rw [stdGaussianPi, h, variance_id_gaussianReal]
  rfl

-- The variance of a weighted sum of the coordinates is the sum of the squared weights.
theorem variance_weighted_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Var[fun ω : ι → ℝ => ∑ i, a i * ω i; stdGaussianPi ι] = ∑ i, a i ^ 2 := by
  have hind : iIndepFun (fun i (ω : ι → ℝ) => id (ω i)) (stdGaussianPi ι) :=
    iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hmem : ∀ i, MemLp (fun ω : ι → ℝ => ω i) 2 (stdGaussianPi ι) := fun i =>
    (memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  rw [variance_sum_const_mul_of_pairwise_indepFun hmem (fun i j hij => hind.indepFun hij) a]
  simp [variance_coordinate]

example : Var[fun ω : Fin 2 → ℝ => 3 * ω 0 + 4 * ω 1; stdGaussianPi (Fin 2)] = 25 := by
  have h := variance_weighted_sum (ι := Fin 2) ![3, 4]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  norm_num

end MathlibExtTest.Probability.Moments.WeightedSumVariance
