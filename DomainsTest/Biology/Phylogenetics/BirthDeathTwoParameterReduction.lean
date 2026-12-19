/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

/-! Tests for the two-parameter reduction: the reparametrization and its net rate, the
denominator identity, and the reduction of `λ p₁₁`, `λ(1−p₀)` and `λq`. -/

namespace DomainsTest.Biology.Phylogenetics.BirthDeathTwoParameterReduction

open Domains.Biology.Phylogenetics.BirthDeathTwoParameterReduction

/-- With `λ = 2`, `μ = 1/2`, `ρ = 1/2` the reparametrized pair is `λ' = 1`, `μ' = -1/2`. -/
theorem reparam_values :
    lamP (1 / 2) 2 = 1 ∧ muP 2 (1 / 2) (1 / 2) = -1 / 2 := by
  constructor
  · norm_num [lamP]
  · norm_num [muP]

/-- The reparametrization preserves the net rate `λ − μ = λ' − μ'`. -/
theorem net_rate : lamP (1 / 2) 2 - muP 2 (1 / 2) (1 / 2) = (2 : ℝ) - 1 / 2 :=
  lamP_sub_muP 2 (1 / 2) (1 / 2)

/-- The denominator is already in the reparametrized coordinates. -/
theorem denom_red (t : ℝ) :
    denom 2 (1 / 2) (1 / 2) t = redDenom 1 (-1 / 2) t := by
  rw [denom_eq_red]
  norm_num [lamP, muP]

/-- `λ p₁₁` is a function of `(λ', μ')` here. -/
theorem p11_red (t : ℝ) :
    2 * p11 2 (1 / 2) (1 / 2) t = redP11 1 (-1 / 2) t := by
  rw [lam_mul_p11_eq]
  norm_num [lamP, muP]

/-- So is `λ(1 − p₀)`. -/
theorem oneMinusP0_red (t : ℝ) :
    2 * oneMinusP0 2 (1 / 2) (1 / 2) t = redOneMinusP0 1 (-1 / 2) t := by
  rw [lam_mul_oneMinusP0_eq]
  norm_num [lamP, muP]

/-- Two triples with the same `(λ', μ') = (1, -1/2)`: `(2, 1/2, 1/2)` and `(4, 5/2, 1/4)`
give the same `λ p₁₁`. -/
theorem p11_invariant (t : ℝ) :
    2 * p11 2 (1 / 2) (1 / 2) t = 4 * p11 4 (5 / 2) (1 / 4) t := by
  rw [lam_mul_p11_eq, lam_mul_p11_eq]
  norm_num [lamP, muP]

/-- The conditioned stem density agrees for those two triples. -/
theorem condStem_invariant (t0 : ℝ) (ts : List ℝ) :
    condStemDensity 2 (1 / 2) (1 / 2) t0 ts = condStemDensity 4 (5 / 2) (1 / 4) t0 ts := by
  refine condStemDensity_eq_of_reparam (by norm_num) (by norm_num) ?_ ?_ t0 ts
  · norm_num [lamP]
  · norm_num [muP]

/-- With `μ/λ = 1/4 < 1 − ρ = 1/2`, no equivalent complete-sampling model exists. -/
theorem no_completeSampling :
    ¬ (∃ lhat mhat : ℝ, 0 < lhat ∧ 0 ≤ mhat ∧
        lamP 1 lhat = lamP (1 / 2) 2 ∧ muP lhat mhat 1 = muP 2 (1 / 2) (1 / 2)) := by
  rw [exists_completeSampling_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end DomainsTest.Biology.Phylogenetics.BirthDeathTwoParameterReduction
