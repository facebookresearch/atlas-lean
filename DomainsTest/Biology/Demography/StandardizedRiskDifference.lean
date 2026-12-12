/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Demography.StandardizedRiskDifference
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Tests for a standardized risk difference averaging stratum differences

A concrete joint mass on binary exposure, response and marker with total mass one, positive mass
in every exposure–marker cell and distinct stratum risks (`d false = 1 / 4`, `d true = 1 / 2`).
At the interior target fraction `w = 1 / 2`, both the standardized risk difference and the
weighted stratum-difference combination equal `3 / 8`, and the public theorem applies with every
hypothesis discharged by computation.

Sources: Hernán and Robins, *Causal Inference: What If*, January 2, 2025 text, §2.3
“Standardization” and Fine Point 4.2 “Transportability”, p. 50;
Huitfeldt, Stensrud and Suzuki, “On the collapsibility of measures of effect in the counterfactual
causal framework”, Emerging Themes in Epidemiology (2019), section “Risk difference”, Eq. (1)
(https://pmc.ncbi.nlm.nih.gov/articles/PMC6322247/), which gives the corresponding formula for
potential-outcome risks. The related absolute interaction contrast is defined by VanderWeele
and Knol (2014), *A Tutorial on Interaction*, §1.2, Eq. (2).
-/

namespace DomainsTest.Biology.StandardizedRiskDifference

open Domains.Biology.StandardizedRiskDifference
open WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

private noncomputable def testMass : Bool → Bool → Bool → ℝ
  | false, false, false => 1 / 8
  | false, true, false => 1 / 8
  | false, false, true => 3 / 16
  | false, true, true => 1 / 16
  | true, false, false => 1 / 16
  | true, true, false => 3 / 16
  | true, false, true => 1 / 16
  | true, true, true => 3 / 16

-- The four stratum risks, giving distinct differences `d false = 1 / 4` and `d true = 1 / 2`.
example :
    stratumRisk testMass false false = 1 / 2 ∧
      stratumRisk testMass false true = 1 / 4 ∧
      stratumRisk testMass true false = 3 / 4 ∧
      stratumRisk testMass true true = 3 / 4 := by
  norm_num [stratumRisk.eq_def, massXZ.eq_def, Fintype.sum_bool, testMass]

-- Both sides equal `3 / 8` at the interior weight `w = 1 / 2`.
example :
    ((1 - 1 / 2) * stratumRisk testMass true false + (1 / 2) * stratumRisk testMass true true) -
        ((1 - 1 / 2) * stratumRisk testMass false false +
          (1 / 2) * stratumRisk testMass false true) = 3 / 8 ∧
      (1 - 1 / 2) * (stratumRisk testMass true false - stratumRisk testMass false false) +
        (1 / 2) * (stratumRisk testMass true true - stratumRisk testMass false true) = 3 / 8 := by
  norm_num [stratumRisk.eq_def, massXZ.eq_def, Fintype.sum_bool, testMass]

-- Client example: the concrete table satisfies every hypothesis of the public theorem.
example :
    let r := fun g e : Bool => stratumRisk testMass e g
    let d := fun g : Bool => r g true - r g false
    let R := fun e : Bool => (1 - (1 / 2 : ℝ)) * r false e + (1 / 2 : ℝ) * r true e
    R true - R false = (1 - (1 / 2 : ℝ)) * d false + (1 / 2 : ℝ) * d true := by
  apply standardizedRiskDifference_eq_weighted_stratumRiskDifferences
  · intro e y g
    cases e <;> cases y <;> cases g <;> norm_num [testMass]
  · norm_num [Fintype.sum_bool, testMass]
  · intro e g
    cases e <;> cases g <;> norm_num [massXZ.eq_def, Fintype.sum_bool, testMass]
  · norm_num
  · norm_num

end DomainsTest.Biology.StandardizedRiskDifference
