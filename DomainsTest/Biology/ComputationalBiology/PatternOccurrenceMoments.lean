/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tests for exact mean and variance of overlapping pattern counts
-/
module

import Domains.Biology.ComputationalBiology.PatternOccurrenceMoments
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.ComputationalBiology.PatternOccurrenceMoments

open Domains.Biology.ComputationalBiology.PatternOccurrenceMoments

private noncomputable def testPi : Bool → ℝ
  | false => 2 / 5
  | true => 3 / 5

private noncomputable def testP : Bool → Bool → ℝ
  | false, false => 1 / 4
  | false, true => 3 / 4
  | true, false => 1 / 2
  | true, true => 1 / 2

private lemma testChain : IsStationaryChain testPi testP where
  stochastic := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    constructor
    · intro a b
      cases a <;> cases b <;> norm_num [testP]
    · intro a
      cases a <;> simp [testP] <;> norm_num
  pi_nonneg a := by cases a <;> norm_num [testPi]
  pi_sum := by simp [testPi]; norm_num
  stationary b := by cases b <;> simp [testPi, testP] <;> norm_num

private def patFT : Fin 2 → Bool := ![false, true]
private def patTT : Fin 2 → Bool := ![true, true]

/-- Concrete check of `expected_occurrences_markov` on a 2-state asymmetric stationary chain. -/
example :
    ∑ w : Fin 4 → Bool, markovProb testPi testP w * occurrences patFT w =
      markovProb testPi testP patFT * (4 - 2 + 1) :=
  expected_occurrences_markov testPi testP testChain 2 (by norm_num) patFT 4 (by norm_num)

private noncomputable def testQ : Bool → ℝ
  | false => 1 / 3
  | true => 2 / 3

private lemma testQ_nonneg : ∀ a : Bool, 0 ≤ testQ a := by
  intro a; cases a <;> norm_num [testQ]

private lemma testQ_sum : ∑ a : Bool, testQ a = 1 := by
  simp [testQ]; norm_num

/-- Concrete check of `variance_occurrences_bernoulli` for the self-overlapping pattern `TT`
under an asymmetric Bernoulli alphabet. -/
example :
    (∑ w : Fin 4 → Bool, bernoulliProb testQ w * (occurrences patTT w : ℝ) ^ 2) -
        (∑ w : Fin 4 → Bool, bernoulliProb testQ w * occurrences patTT w) ^ 2 =
      4 * (bernoulliProb testQ patTT *
          (2 * autocorrAt1 testQ patTT - 1 - (2 * 2 - 1) * bernoulliProb testQ patTT)) +
        bernoulliProb testQ patTT *
          ((2 - 1) * (3 * 2 - 1) * bernoulliProb testQ patTT -
            (2 - 1) * (2 * autocorrAt1 testQ patTT - 1) - 2 * autocorrDerivAt1 testQ patTT) :=
  variance_occurrences_bernoulli testQ testQ_nonneg testQ_sum 2 (by norm_num) patTT
    (by simp [bernoulliProb, patTT, testQ, Fin.prod_univ_two])
    4 (by norm_num)

/-- Concrete check of `variance_occurrences_bernoulli` for the non-overlapping pattern `FT`. -/
example :
    (∑ w : Fin 3 → Bool, bernoulliProb testQ w * (occurrences patFT w : ℝ) ^ 2) -
        (∑ w : Fin 3 → Bool, bernoulliProb testQ w * occurrences patFT w) ^ 2 =
      3 * (bernoulliProb testQ patFT *
          (2 * autocorrAt1 testQ patFT - 1 - (2 * 2 - 1) * bernoulliProb testQ patFT)) +
        bernoulliProb testQ patFT *
          ((2 - 1) * (3 * 2 - 1) * bernoulliProb testQ patFT -
            (2 - 1) * (2 * autocorrAt1 testQ patFT - 1) - 2 * autocorrDerivAt1 testQ patFT) :=
  variance_occurrences_bernoulli testQ testQ_nonneg testQ_sum 2 (by norm_num) patFT
    (by simp [bernoulliProb, patFT, testQ, Fin.prod_univ_two])
    3 (by norm_num)

end DomainsTest.Biology.ComputationalBiology.PatternOccurrenceMoments
