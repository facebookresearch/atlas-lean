/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BinomialLogContrast

open MeasureTheory ProbabilityTheory
open scoped unitInterval

-- For one binomial trial with success probability 1/2, the log of either observed
-- frequency is zero. Thus a first-order variance term is not an exact finite-sample one.
example : (fun j : Fin 2 ↦ Real.log (j.val / (1 : ℝ))) = fun _ ↦ 0 := by
  funext j
  fin_cases j <;> norm_num

-- A difference of logs has a plus sign on both independent variance terms.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin 2 → Ω → ℝ} {n : Fin 2 → ℕ} {p : Fin 2 → I}
    (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < (p i : ℝ))
    (hlaw : ∀ i, HasLaw (X i) Bin(ℝ, n i, p i) P) (hind : iIndepFun X P) :
    Var[∑ i, fun ω ↦ ((![1, -1] i : ℝ) / (n i * (p i : ℝ))) * X i ω; P] =
      (1 - (p 0 : ℝ)) / (n 0 * (p 0 : ℝ)) + (1 - (p 1 : ℝ)) / (n 1 * (p 1 : ℝ)) := by
  rw [variance_binomial_log_contrast_linearization _ hn hp hlaw hind]
  simp [Fin.sum_univ_two]
