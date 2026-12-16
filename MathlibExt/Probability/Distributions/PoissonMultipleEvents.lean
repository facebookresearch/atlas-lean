/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-! # A bound for two or more Poisson events -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- **Two or more Poisson events.** A Poisson random variable of mean $r\geq 0$ is at least two
with probability at most $r^2$.

Source: derived here from the probabilities of zero and one event and $1-r\le e^{-r}$. -/
theorem poissonMeasure_real_ge_two_le_sq (r : ℝ≥0) :
    (poissonMeasure r).real (Ici (2 : ℕ)) ≤ (r : ℝ) ^ 2 := by
  have h := probReal_add_probReal_compl (μ := poissonMeasure r) (s := Iio (2 : ℕ))
    measurableSet_Iio
  rw [compl_Iio] at h
  have hsmall : Iio (2 : ℕ) = {0} ∪ {1} := by
    ext n
    simp only [mem_Iio, mem_union, mem_singleton_iff]
    omega
  rw [hsmall, measureReal_union (by simp) (measurableSet_singleton _)] at h
  norm_num [poissonMeasure_real_singleton] at h
  have hbound := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r : ℝ)))
    (show 0 ≤ 1 + (r : ℝ) by positivity)
  nlinarith only [h, hbound]

/-- **Several Poisson events across a finite family.** Let $J$ and $I$ be finite index sets.
On a common probability space, for each $j\in J$, suppose the family $(X_{ji})_i$ is mutually
independent, with $X_{ji}$ Poisson of mean $r_{ji}$. The probability that
$\sum_{i\in I}X_{ji}\geq 2$ for at least one $j\in J$ is at most
$\sum_{j\in J}\bigl(\sum_{i\in I}r_{ji}\bigr)^2$. No independence is needed between
different $j$.

Source: derived here by Poisson superposition and the union bound. -/
theorem measureReal_iUnion_sum_ge_two_le {Ω ι J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (js : Finset J) (is : Finset ι)
    (X : J → ι → Ω → ℕ) (r : J → ι → ℝ≥0)
    (hind : ∀ j ∈ js, iIndepFun (X j) P)
    (hX : ∀ j ∈ js, ∀ i, HasLaw (X j i) (poissonMeasure (r j i)) P) :
    P.real (⋃ j ∈ js, {ω | 2 ≤ ∑ i ∈ is, X j i ω}) ≤
      ∑ j ∈ js, (↑(∑ i ∈ is, r j i) : ℝ) ^ 2 := by
  classical
  refine (measureReal_biUnion_finset_le js _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hl := (hind j hj).hasLaw_sum_poissonMeasure (hX j hj) is
  have he := hl.measureReal_eq (p := fun k : ℕ ↦ 2 ≤ k) measurableSet_Ici
  simp only [Finset.sum_apply] at he
  rw [he]
  exact poissonMeasure_real_ge_two_le_sq _

end ProbabilityTheory
