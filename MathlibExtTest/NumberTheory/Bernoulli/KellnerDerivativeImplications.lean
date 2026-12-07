/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.KellnerDerivativeImplications
import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff

open MetaMathlibExt

-- At n = 2 the coprime part is the empty product; at n = 3 the base-two digits are 11.
example : 2 ∈ bernoulliIntegralDerivativeIndices 1 ∧ 3 ∉ bernoulliIntegralDerivativeIndices 1 := by
  constructor
  · apply (bernoulli_derivative_integral_iff 2 (by decide)).1.mpr
    simpa using congrArg (fun l : List ℕ => l[1]!) bernoulliDiffDenominatorCoprimePart_small
  · intro hn
    have hpart := (bernoulli_derivative_integral_iff 3 (by decide)).1.mp hn
    have hd : 2 ∣ bernoulliDiffDenominatorCoprimePart 3 :=
      (prime_dvd_bernoulliDiffDenominatorCoprimePart_iff Nat.prime_two).mpr (by decide)
    exact Nat.prime_two.ne_one (Nat.dvd_one.mp (hpart ▸ hd))

-- The only eligible large prime for n = 5 is 3, since 5 = 12 in base three.
-- There is none for n = 4. Count factors in the two hand-computed products.
example : ArithmeticFunction.cardDistinctFactors (bernoulliDiffDenominatorLargePart 4) = 0 ∧
    ArithmeticFunction.cardDistinctFactors (bernoulliDiffDenominatorLargePart 5) = 1 := by
  have h4 : bernoulliDiffDenominatorLargePart 4 = 1 := by
    simpa using congrArg (fun l : List ℕ => l[0]!) bernoulliDiffDenominatorLargePart_small
  have h5 : bernoulliDiffDenominatorLargePart 5 = 3 := by
    simpa using congrArg (fun l : List ℕ => l[1]!) bernoulliDiffDenominatorLargePart_small
  rw [h4, h5, ArithmeticFunction.cardDistinctFactors_one,
    ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_three]
  exact ⟨rfl, rfl⟩

example (h : KellnerLargePartConjecture) : 60 ∈ bernoulliIntegralDerivativeIndices 1 := by
  rw [kellner_conjectures_imply_bernoulli_integral_derivative_conjectures.1 h]
  simp

example (h : KellnerLargePartAsymptoticConjecture) : (bernoulliIntegralDerivativeIndices 1).Finite :=
  kellner_conjectures_imply_bernoulli_integral_derivative_conjectures.2 h
