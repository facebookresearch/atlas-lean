/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

/-! # Void probability for independent Poisson counts -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- For independent Poisson counts indexed by a finite type, with nonnegative finite means
`r i`, the probability of seeing zero at every index in a finite subset `s` is the exponential
of minus the sum of the means on `s`. Counts outside `s` are unrestricted.

Sources: S. Roch and S. Snir, arXiv:1206.3520, §3.2, proof of Lemma 1
(https://arxiv.org/abs/1206.3520); finite product formulation derived here. -/
theorem pi_poissonMeasure_zero_on {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) (s : Finset ι) :
    (Measure.pi fun i => poissonMeasure (r i)) {k | ∀ i ∈ s, k i = 0} =
      ENNReal.ofReal (Real.exp (-(∑ i ∈ s, (r i : ℝ)))) := by
  classical
  change (Measure.pi fun i => poissonMeasure (r i))
    ((s : Set ι).pi fun _ => ({0} : Set ℕ)) = _
  rw [Measure.pi_pi_finset]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, poissonMeasure_singleton]
    simp

end ProbabilityTheory
