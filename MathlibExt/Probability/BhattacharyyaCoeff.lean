/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The Bhattacharyya coefficient

The Bhattacharyya coefficient `∑ x, √(p x * q x)` of two nonnegative vectors on a finite type.
This small module lets information-theoretic and quantum developments share the definition
without importing each other. The definition keeps the name
`MathlibExt.Quantum.ClassicalFuchsVanDeGraaf.bhattacharyyaCoeff`, which
`MathlibExt.Quantum.ClassicalFuchsVanDeGraaf` re-exports.
-/

@[expose] public section

namespace MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

/-- The Bhattacharyya coefficient `∑ x, √(p x * q x)` of two nonnegative vectors on a finite
type: the unsquared classical (root) fidelity of two probability vectors. -/
noncomputable def bhattacharyyaCoeff {S : Type*} [Fintype S] (p q : S → ℝ) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

/-- The Bhattacharyya coefficient is symmetric in its two arguments. -/
theorem bhattacharyyaCoeff_comm {S : Type*} [Fintype S] (p q : S → ℝ) :
    bhattacharyyaCoeff p q = bhattacharyyaCoeff q p := by
  unfold bhattacharyyaCoeff
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [mul_comm]

/-- For a nonnegative vector, its self-coefficient is its total mass. -/
theorem bhattacharyyaCoeff_self_eq_sum {S : Type*} [Fintype S] (p : S → ℝ)
    (hp : ∀ x, 0 ≤ p x) : bhattacharyyaCoeff p p = ∑ x, p x := by
  unfold bhattacharyyaCoeff
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [show p x * p x = (p x) ^ 2 by rw [pow_two],
    Real.sqrt_sq_eq_abs, abs_of_nonneg (hp x)]

/-- A nonnegative probability vector has self-coefficient one. -/
theorem bhattacharyyaCoeff_self_eq_one {S : Type*} [Fintype S] (p : S → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1) : bhattacharyyaCoeff p p = 1 := by
  rw [bhattacharyyaCoeff_self_eq_sum p hp, hpsum]

end MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

end
