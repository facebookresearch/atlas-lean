/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialProductsErdosProblem397Wanted

namespace MathlibExt.NumberTheory.CentralBinomialProductsErdosProblem397Wanted

/-- The statement is proved and available under its name. -/
example : ¬ finitelyManyCentralBinomialProductEqualities :=
  finitelyManyCentralBinomialProductEqualities_refuted

/-- The first solution, `a = 2` and `c = 49`: `{2, 6, 49}` and `{3, 4, 50}` are disjoint with equal
products of central binomial coefficients. -/
example : Nat.centralBinom 2 * Nat.centralBinom 6 * Nat.centralBinom 49 =
    Nat.centralBinom 3 * Nat.centralBinom 4 * Nat.centralBinom 50 := by
  have := centralBinom_identity 2
  norm_num at this
  exact this

/-- The sets of Somani's family for `a = 2`. -/
example : solutionLeft 2 = {2, 6, 49} ∧ solutionRight 2 = {3, 4, 50} := by
  simp [solutionLeft, solutionRight]

example (a : ℕ) (ha : 2 ≤ a) : Disjoint (solutionLeft a) (solutionRight a) :=
  disjoint_solutionLeft_solutionRight a ha

end MathlibExt.NumberTheory.CentralBinomialProductsErdosProblem397Wanted
