/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRangeSampler
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Week 11: maximize on a range chosen in advance

Checked solutions for week 11. The deterministic moving-menu counterexample with values `1`
and `5` is Part II of `Capstone.lean`; this file covers lotteries.
-/

namespace AlgorithmicMechanismDesign.Ranges

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange

/-- A menu of two laws on `{false, true}`: the fair coin and the point mass on `true`. -/
noncomputable def menu (k : Bool) : PMF Bool := if k then PMF.pure true else fairLaw

/-- One agent valuing `false` at `1` and `true` at `5`. -/
def θ : Bool → ℝ := fun a ↦ if a then 5 else 1

/-- **Exercise 11.1 (compute).** Expected values of the two laws: `3` for the fair coin and `5`
for the point mass, so an expected-welfare maximizer on this menu picks the point mass. -/
theorem ex11_1_expectations :
    expectation fairLaw θ = 3 ∧ expectation (PMF.pure true) θ = 5 := by
  rw [expectation_fairLaw, expectation_pure]
  norm_num [θ]

/-- Normalization is built in: the fair coin's masses sum to one. -/
theorem ex11_1_normalized : ∑ a, (fairLaw a).toReal = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one fairLaw

/-- **Exercise 11.2 (prove).** Every finite nonempty menu has a sampler that is truthful in
expectation with realized Groves payments, here with zero pivots and two agents. -/
theorem ex11_2_sampler :
    (CommonSeed.argmaxMechanism menu (fun (_ : Fin 2) _ ↦ (0 : ℝ))).IsTruthfulInExpectation
      (Taxation.quasilinearUtility (fun _ θ ↦ θ)) :=
  CommonSeed.argmaxMechanism_isTruthfulInExpectation menu (fun _ _ _ ↦ rfl)

/-- The deviation step for any MIDR rule on the menu: a lie's law has no more true expected
welfare than the truthful law. -/
theorem ex11_2_deviation {L : (Fin 2 → Bool → ℝ) → Set.range menu}
    (hL : IsMaximalInDistributionalRange (Set.range menu) L) (v v' : Fin 2 → Bool → ℝ) :
    expectedWelfare v (L v' : PMF Bool) ≤ expectedWelfare v (L v : PMF Bool) :=
  hL.expectedWelfare_le v v'

/-- **Exercise 11.3 (refute).** Truthful in expectation is not universally truthful: the fair
report-switched coin gives every report the same expected utility, yet for the seed `true` the
truthful report gets `0` and the lie gets `1`. -/
theorem ex11_3_coupling :
    fairCoinMechanism.IsTruthfulInExpectation (Taxation.quasilinearUtility (fun _ θ ↦ θ)) ∧
      ¬ fairCoinMechanism.IsUniversallyTruthful (Taxation.quasilinearUtility (fun _ θ ↦ θ)) ∧
      Taxation.quasilinearUtility (V := fun _ : Unit ↦ Bool → ℝ) (fun _ θ ↦ θ) ()
          (MaximalInRange.highTrue ())
          (coinRule true MaximalInRange.highTrue) = 0 ∧
      Taxation.quasilinearUtility (V := fun _ : Unit ↦ Bool → ℝ) (fun _ θ ↦ θ) ()
          (MaximalInRange.highTrue ())
          (coinRule true (Function.update MaximalInRange.highTrue () fun _ ↦ 0)) = 1 :=
  ⟨fairCoin_isTruthfulInExpectation, fairCoin_not_isUniversallyTruthful,
    coinRule_true_profitable_lie.1, coinRule_true_profitable_lie.2⟩

/-- The expected utility of the fair coin is the same for every report. -/
theorem ex11_3_same_expectation (r : Unit → Bool → ℝ) :
    fairCoinMechanism.HasExpectedUtility (Taxation.quasilinearUtility (fun _ θ ↦ θ)) () θ r 3 := by
  have h := fairCoin_hasExpectedUtility θ r
  norm_num [θ] at h
  exact h

end AlgorithmicMechanismDesign.Ranges
