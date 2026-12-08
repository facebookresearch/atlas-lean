/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.InformationTiming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # When participation may depend on information

One agent's two types have equal probability. A fixed outcome yields payoffs minus one and
three. The agent would sign up before seeing its type, but not after seeing the low type.
For incentives, three equally likely types can all gain from a cyclic change of reports, even
though each constant report does worse than truthful play.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.InformationTiming

open MathlibExt.GameTheory.MechanismDesign Finset

private abbrev Profile := Unit → Bool

private noncomputable def prior (_ : Profile) : ℝ := 1 / 2

private lemma nonneg (θ : Profile) : 0 ≤ prior θ := by norm_num [prior]

private lemma sum_profile (f : Profile → ℝ) :
    ∑ θ, f θ = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool) f (fun b ↦ f fun _ ↦ b) ?_, Fintype.sum_bool]
  intro θ
  congr 1

private lemma mass : ∑ θ, prior θ = 1 := by rw [sum_profile]; norm_num [prior]

private def risky (_ : Unit) (θ : Profile) (_ : Unit) : ℝ := if θ () then 3 else -1

example : exAnteUtility prior nonneg mass risky () (fun _ ↦ ()) = 1 := by
  rw [exAnteUtility, sum_profile]
  norm_num [prior, risky]

-- The slice includes its prior mass of one half; the conditional payoff itself is minus one.
example : interimUtility prior risky () false (fun _ ↦ ()) = -(1 / 2 : ℝ) := by
  rw [interimUtility, sum_filter, sum_profile]
  norm_num [prior, risky]

private abbrev Three := Unit → Fin 3

private noncomputable def p3 (_ : Three) : ℝ := 1 / 3

private def cyclePay (_ : Unit) (θ : Three) (r : Fin 3) : ℝ :=
  if r = θ () then 1 else if r = θ () + 1 then 2 else -1

private lemma sum_three (q : Three → ℝ) :
    ∑ θ, q θ = q (fun _ ↦ 0) + q (fun _ ↦ 1) + q (fun _ ↦ 2) := by
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (Fin 3)) q (fun r ↦ q fun _ ↦ r) ?_,
    Fin.sum_univ_three]
  intro θ
  congr 1

private lemma p3_nonneg (θ : Three) : 0 ≤ p3 θ := by norm_num [p3]

private lemma p3_mass : ∑ θ, p3 θ = 1 := by rw [sum_three]; norm_num [p3]

-- Truth gives 1; every constant report has payoff 2/3, but cycling the report gives 2.
example : exAnteUtility p3 p3_nonneg p3_mass cyclePay () (fun θ ↦ θ ()) = 1 ∧
    (∀ r : Fin 3, exAnteUtility p3 p3_nonneg p3_mass cyclePay () (fun _ ↦ r) = 2 / 3) ∧
    exAnteUtility p3 p3_nonneg p3_mass cyclePay () (fun θ ↦ θ () + 1) = 2 := by
  simp only [exAnteUtility, sum_three]
  constructor
  · norm_num [cyclePay, p3]
  constructor
  · intro r
    fin_cases r <;> norm_num [cyclePay, p3]
  · norm_num [cyclePay, p3]

example : ¬ IsExAnteIncentiveCompatible p3 p3_nonneg p3_mass cyclePay (fun θ ↦ θ ()) := by
  intro h
  have bad := h () (fun t ↦ t + 1)
  dsimp only [exAnteUtility] at bad
  rw [sum_three, sum_three] at bad
  norm_num [Function.update, cyclePay, p3] at bad

private def matchPay (_ : Unit) (θ : Profile) (b : Bool) : ℝ := if θ () = b then 1 else 0

example : IsExAnteIncentiveCompatible prior nonneg mass matchPay (fun θ ↦ θ ()) := by
  apply (isExAnteIncentiveCompatible_iff nonneg mass _ _).2
  apply isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible
    (w := fun (_ : Unit) (t b : Bool) ↦ if t = b then (1 : ℝ) else 0) _ nonneg mass
  intro i θ r
  cases i
  simp only [Function.update_self, ite_true]
  split <;> norm_num

-- At a null type the unnormalized constraints contribute zero. The alternative announcement
-- would improve the low type's realized payoff, but does not improve the ex-ante expectation.
private def nullPrior (θ : Profile) : ℝ := if θ () then 1 else 0

private lemma null_nonneg (θ : Profile) : 0 ≤ nullPrior θ := by
  unfold nullPrior
  split <;> norm_num

private lemma null_mass : ∑ θ, nullPrior θ = 1 := by rw [sum_profile]; norm_num [nullPrior]

private def alwaysTrue (_ : Unit) (_ : Profile) (b : Bool) : ℝ := if b then 1 else 0

private lemma null_truthful :
    IsExAnteIncentiveCompatible nullPrior null_nonneg null_mass alwaysTrue (fun θ ↦ θ ()) := by
  intro i d
  cases i
  unfold exAnteUtility
  rw [sum_profile, sum_profile]
  cases h : d true <;> norm_num [nullPrior, alwaysTrue, Function.update, h]

example : IsBayesIncentiveCompatible nullPrior null_nonneg null_mass alwaysTrue (fun θ ↦ θ ()) :=
  (isExAnteIncentiveCompatible_iff _ _ _ _).1 null_truthful

example : ¬ IsDominantStrategyIncentiveCompatible
    (fun (_ : Unit) (_ : Bool) (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun θ ↦ θ ()) := by
  intro h
  have bad := h () (fun _ ↦ false) true
  norm_num [Function.update] at bad

example : ¬ IsExAnteIncentiveCompatible prior nonneg mass alwaysTrue (fun θ ↦ θ ()) := by
  intro h
  have bad := h () (fun _ ↦ true)
  dsimp only [exAnteUtility] at bad
  rw [sum_profile, sum_profile] at bad
  norm_num [alwaysTrue, prior, Function.update] at bad

-- Dividing the low type's slice utility by its positive marginal gives its conditional payoff.
example : interimUtility prior risky () false (fun _ ↦ ()) /
    (∑ θ : Profile with θ () = false, prior θ) = -1 := by
  rw [interimUtility, sum_filter, sum_filter, sum_profile, sum_profile]
  norm_num [prior, risky]

end MathlibExtTest.GameTheory.MechanismDesign.InformationTiming
