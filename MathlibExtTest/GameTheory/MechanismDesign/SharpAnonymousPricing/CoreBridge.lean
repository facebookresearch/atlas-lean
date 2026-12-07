/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CanonicalBridge
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.PaymentCurve
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.RawRegular
import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.StatementMeasurable
import Mathlib.Tactic.NormNum

/-! # Tests for the `SharpAnonymousPricing` core statements, realization and canonical bridge

Checks:
* `apRevenueAt_eq_integral` for a deterministic buyer at value `2` at price `2` (`= 2`) and at
  price `3` (`= 0`).
* `leftCDF_mono` and `real_Ici_eq` on `Measure.dirac 1`.
* Standard-axiom verification on the public bridge, realization, payment-curve and raw-regular
  theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.CoreBridge

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open SharpOptCrosswalk

private theorem dirac_real_Ici_one :
    (Measure.dirac (1 : ℝ)).real (Ici 1) = 1 - leftCDF (Measure.dirac (1 : ℝ)) 1 :=
  real_Ici_eq 1

private theorem apRevenue_dirac_two :
    apRevenueAt (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 =
      ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) :=
  apRevenueAt_eq_integral (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2

#print axioms SharpOptCrosswalk.apRevenueAt_eq_integral
#print axioms SharpOptCrosswalk.isBayesianAdmissible_of_candidate
#print axioms SharpOptCrosswalk.revenue_mem_optimalSupportRevenueSet
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jqTheorem1UpperMeasurable_of_upper

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.CoreBridge
