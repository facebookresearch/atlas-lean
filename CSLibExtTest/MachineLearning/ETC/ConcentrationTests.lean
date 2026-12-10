/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.ETC.Concentration
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Concentration for explore-then-commit: tests

* The bound also holds for the event in the source's form,
  `μ̂_i(m) - μ_i - (μ̂_a(m) - μ_a) ≥ Δ`.
* For `a = i` the event is the whole space and the bound is `1`, so the bound is attained.
* For two Gaussian arms with means `1` and `0` and variance `1`, the mean of the first `m` entries
  of arm `0`'s stack is at most that of arm `1` with probability at most `exp (-m / 4)`.
-/

namespace CSLibExtTest.MachineLearning.ETC.Concentration

open MeasureTheory ProbabilityTheory Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB Cslib.MachineLearning.ETC

variable {k : ℕ}

/-! ## The event and the edge case `a = i` -/

/-- The bound for the event written as in the source: the centred mean of arm `i` exceeds that of
arm `a` by at least the gap. -/
example (ν : StochasticBandit k)
    (hν : ∀ j, HasSubgaussianMGF (fun x ↦ x - ν.mean j) 1 (ν.law j)) {a i : Fin k}
    (hΔ : 0 ≤ ν.mean a - ν.mean i) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | ν.mean a - ν.mean i ≤
          empMean (fun s ↦ x s i) m - ν.mean i - (empMean (fun s ↦ x s a) m - ν.mean a)} ≤
      exp (-(m : ℝ) * (ν.mean a - ν.mean i) ^ 2 / 4) := by
  have hset : {x : ℕ → Fin k → ℝ | ν.mean a - ν.mean i ≤
      empMean (fun s ↦ x s i) m - ν.mean i - (empMean (fun s ↦ x s a) m - ν.mean a)} =
      {x | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s i) m} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact measureReal_empMean_le_empMean_le_exp hν hΔ m

/-- For `a = i` the event holds for every stack and the bound is `1`: the bound is attained. -/
example (ν : StochasticBandit k) (a : Fin k) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).real
        {x | empMean (fun s ↦ x s a) m ≤ empMean (fun s ↦ x s a) m} =
      exp (-(m : ℝ) * (ν.mean a - ν.mean a) ^ 2 / 4) := by
  simp

/-! ## Two Gaussian arms -/

/-- Gaussian rewards with variance `1` are `1`-subgaussian. -/
public theorem hasSubgaussianMGF_gaussianReal_sub (μ : ℝ) :
    HasSubgaussianMGF (fun x ↦ x - μ) 1 (gaussianReal μ 1) := by
  rw [← HasSubgaussianMGF.id_map_iff (X := fun x : ℝ ↦ x - μ) (by fun_prop),
    gaussianReal_map_sub_const, sub_self]
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-- The bandit whose arm `j` has Gaussian rewards with mean `μ j` and variance `1`. -/
@[expose] public noncomputable def gaussianBandit (μ : Fin k → ℝ) : StochasticBandit k :=
  ⟨fun j ↦ gaussianReal (μ j) 1, fun _ ↦ inferInstance⟩

public theorem mean_gaussianBandit (μ : Fin k → ℝ) (j : Fin k) :
    (gaussianBandit μ).mean j = μ j :=
  integral_id_gaussianReal

/-- For two Gaussian arms with means `1` and `0`, the mean of the first `m` entries of arm `0`'s
stack is at most that of arm `1` with probability at most `exp (-m / 4)`. -/
example (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi (gaussianBandit ![(1 : ℝ), 0]).law).real
        {x | empMean (fun s ↦ x s 0) m ≤ empMean (fun s ↦ x s 1) m} ≤ exp (-(m : ℝ) / 4) := by
  have h := measureReal_empMean_le_empMean_le_exp (ν := gaussianBandit ![(1 : ℝ), 0])
    (fun j ↦ by rw [mean_gaussianBandit]; exact hasSubgaussianMGF_gaussianReal_sub _)
    (a := 0) (i := 1) (by simp [mean_gaussianBandit]) m
  simpa [mean_gaussianBandit] using h

end CSLibExtTest.MachineLearning.ETC.Concentration
