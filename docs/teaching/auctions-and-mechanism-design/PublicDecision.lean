/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GameTheory.MechanismDesign.GrovesParticipation
import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Signed valuations for a public decision

The alternatives are to build or not to build. The second alternative gives everyone zero.
The reports for building may be negative. In the two-agent table the legal reports are −2, 1, 3;
the decision does not build on a welfare tie. Charges are paid to the seller.
-/

namespace AtlasTeaching.Auctions.PublicDecision

open MathlibExt.GameTheory.MechanismDesign.VCG

private def values {n : ℕ} (b : Fin n → ℤ) (i : Fin n) (a : Bool) : ℝ :=
  if a then (b i : ℝ) else 0

private noncomputable def choose {n : ℕ} (v : Fin n → Bool → ℝ) :=
  decide (welfare v false < welfare v true)

private def level (r : Fin 3) : ℤ := ![-2, 1, 3] r
private def build (x y : ℤ) : Bool := decide (0 < x + y)
private def charge (other : ℤ) (a : Bool) : ℤ := max 0 other - if a then other else 0
private def payoff (v msg other : ℤ) (fee : Bool) : ℤ :=
  let a := build msg other
  (if a then v else 0) - charge other a - (if fee then other else 0)

-- 3 × 3 true profiles, two choices of deviator, three legal reports and both fee regimes.
example : ∀ (x y r : Fin 3) (fee : Bool),
    payoff (level x) (level r) (level y) fee ≤ payoff (level x) (level x) (level y) fee ∧
    payoff (level y) (level r) (level x) fee ≤ payoff (level y) (level y) (level x) fee := by
  decide +kernel

private lemma choose_two (x y : ℤ) : choose (values ![x,y]) = build x y := by
  simp [choose, build, welfare_fin_two, values, ← Int.cast_add]

-- A table payment is exactly the actual Clarke charge for the chosen alternative.
private lemma actual_payment (x y : Fin 3) (i : Fin 2) :
    grovesPayment choose clarkePivot (values ![level x,level y]) i =
      (charge (if i = 0 then level y else level x) (build (level x) (level y)) : ℝ) := by
  rw [grovesPayment_clarke_bool, choose_two]
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    norm_num [welfare_fin_two, values, level, charge, build]

-- At a signed profile (4,−1,−2) build is efficient but two participants lose money in utility.
private def three : Fin 3 → Bool → ℝ := values ![4,-1,-2]

example : choose three = true ∧ (fun i ↦ grovesPayment choose clarkePivot three i) = ![3,0,0] ∧
    (fun i ↦ three i (choose three) - grovesPayment choose clarkePivot three i) = ![1,-1,-2] := by
  have w : choose three = true := by norm_num [choose, three, values, welfare, Fin.sum_univ_three]
  refine ⟨w, ?_, ?_⟩ <;> funext i <;> rw [grovesPayment_clarke_bool] <;>
    simp only [w] <;> fin_cases i <;> norm_num [three, values, welfare, Fin.sum_univ_three]

-- A negative valuation does not force a participation failure: the negative alternative
-- need not be chosen. Here both Groves utilities are nonnegative at the actual profile.
private def mixed (i : Fin 2) (a : Bool) : ℝ := if i = 0 then 0 else if a then 1 else -1

example : mixed 1 false < 0 ∧ ∀ i, 0 ≤ mixed i (choose mixed) -
    grovesPayment choose clarkePivot mixed i := by
  have w : choose mixed = true := by norm_num [choose, welfare_fin_two, mixed]
  refine ⟨by norm_num [mixed], ?_⟩
  intro i
  rw [grovesPayment_clarke_bool, w]
  fin_cases i <;> norm_num [welfare_fin_two, mixed]

-- On nonnegative project values (0,3), adding the other report (3) to the pivot charge
-- makes the first bidder's truthful utility −3 even though the unshifted charge is zero.
example : values (![0,3] : Fin 2 → ℤ) 0 (choose (values ![0,3])) -
      (grovesPayment choose clarkePivot (values ![0,3]) 0 + 3) = -3 := by
  rw [grovesPayment_clarke_bool, choose_two]
  norm_num [welfare_fin_two, build, values]

end AtlasTeaching.Auctions.PublicDecision
