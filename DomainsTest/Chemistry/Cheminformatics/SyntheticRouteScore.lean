/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Cheminformatics.SyntheticRouteScore
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Checks for synthetic route scores

The example route has positive hourly rates and target amount and uses only nonnegative
resources. It distinguishes reciprocal rate weighting from equal rates, free intermediates from
massless inputs, and doubling every setup from running the same batch twice. The zero-target
example checks only the real-valued extension, not a physical score for a failed route.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.SyntheticRouteScore

private noncomputable def mixed : Step Bool where
  inputs := {false, true}
  humanTime := 3 / 2
  machineTime := 8
  humanRate := 2
  machineRate := 1
  amount := fun i ↦ if i then 3 else 2
  price := fun i ↦ if i then 0 else 2
  molarMass := fun i ↦ if i then 1 else 3

private noncomputable def manual : Step Bool where
  inputs := {true}
  humanTime := 2
  machineTime := 0
  humanRate := 3
  machineRate := 1
  amount := fun _ ↦ 1
  price := fun _ ↦ 0
  molarMass := fun _ ↦ 5

private noncomputable def ledger (j : Bool) : Step Bool := if j then manual else mixed

-- Weighted times (3, 4) give 5. Expenditure is 3 + 8 + 4; mass is 6 + 3.
example : routeScore.stepScore mixed = 675 := by
  norm_num [routeScore.stepScore, routeScore.timeCost, mixed, Finset.sum_insert]

-- A reference sample of mass 10 and amount 2 gives molar mass 5, not consumed mass 10.
-- Three units are consumed; the second measured material is listed but none of it is consumed.
example : routeScoreOfReferenceSamples {true} (fun _ ↦ ({false, true} : Finset Bool))
    (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ i ↦ if i then 0 else 3)
    (fun _ i ↦ if i then 7 else 0) (fun _ i ↦ if i then 18 else 10) (fun _ _ ↦ 2)
    (fun _ _ ↦ by norm_num) 5 = 3 := by
  norm_num [routeScoreOfReferenceSamples, routeScore, routeScore.stepScore, routeScore.timeCost,
    Step.ofReferenceSamples, _root_.Chemistry.Amounts.molarMass, Finset.sum_insert]

-- Equal nonzero rates remove both weights, even when neither rate is one.
example : routeScore.timeCost { mixed with
    humanTime := 3, machineTime := 4, humanRate := 7, machineRate := 7 } = 5 := by
  norm_num [routeScore.timeCost, mixed]

-- The formula gives 6, not the separate manual-only reporting value 2.
example : routeScore.timeCost manual = 6 := by
  norm_num [routeScore.timeCost, manual]

-- Free intermediate: expenditure is labour alone, but the full mass 5 still counts.
example : routeScore.stepScore manual = 180 := by
  norm_num [routeScore.stepScore, routeScore.timeCost, manual]

example : routeScore {false, true} ledger 5 = 171 := by
  norm_num [routeScore, ledger, mixed, manual, routeScore.stepScore, routeScore.timeCost,
    Finset.sum_insert]

-- Two separate identical batches: 1,710 / 10, not a larger individual setup.
example : routeScore (({false, true} : Finset Bool) ×ˢ {false, true}) (fun j ↦ ledger j.2) 10 =
    routeScore {false, true} ledger 5 := by
  convert routeScore_replicate ({false, true} : Finset Bool) (by simp) {false, true} ledger 5
    using 1
  norm_num

-- Twice the resources inside every setup and twice the output: 684, not 171.
example : routeScore {false, true} (fun j ↦ { ledger j with
    humanTime := 2 * (ledger j).humanTime
    machineTime := 2 * (ledger j).machineTime
    amount := fun i ↦ 2 * (ledger j).amount i }) 10 = 684 := by
  norm_num [routeScore, ledger, mixed, manual, routeScore.stepScore, routeScore.timeCost,
    Finset.sum_insert]

-- Removing all consumed mass kills the product; it does not leave a time-per-product score.
example : routeScore {true} (fun _ ↦ { manual with molarMass := fun _ ↦ 0 }) 1 = 0 := by
  simp [routeScore, routeScore.stepScore, manual]

-- No unconditional monotonicity in a single hourly rate: the human-only time weight falls.
example : routeScore {true} (fun _ ↦ { manual with machineRate := 2 }) 1 <
    routeScore {true} (fun _ ↦ manual) 1 := by
  norm_num [routeScore, routeScore.stepScore, routeScore.timeCost, manual]

example : routeScore {false, true} ledger 0 = 0 := by simp [routeScore]

end Domains.Chemistry.Cheminformatics.SyntheticRouteScore
