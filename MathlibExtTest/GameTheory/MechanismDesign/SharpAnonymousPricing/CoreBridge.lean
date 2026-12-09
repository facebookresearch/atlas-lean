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
* `leftCDF_mono` and `real_Ici_eq` on `Measure.dirac 1`.
* `apRevenueAt_eq_integral` for one deterministic buyer at value `2`, together with the concrete
  values `apRevenueAt = 2` at price `2` (tie buys) and `apRevenueAt = 0` at price `3` (no sale).
* Standard-axiom verification on the public bridge, realization, payment-curve, raw-regular, and
  measurable-target theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.CoreBridge

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open SharpOptCrosswalk

private theorem dirac_real_Ici_one :
    (Measure.dirac (1 : ℝ)).real (Ici 1) = 1 - leftCDF (Measure.dirac (1 : ℝ)) 1 :=
  real_Ici_eq 1

private theorem dirac_leftCDF_mono :
    leftCDF (Measure.dirac (1 : ℝ)) 0 ≤ leftCDF (Measure.dirac (1 : ℝ)) 2 :=
  leftCDF_mono (by norm_num)

private theorem apRevenue_dirac_two_integral :
    apRevenueAt (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 =
      ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) :=
  apRevenueAt_eq_integral (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2

private theorem apRevenue_dirac_two_val :
    apRevenueAt (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 2 = 2 := by
  simp [apRevenueAt, leftCDF, Measure.real, Measure.dirac_apply' _ measurableSet_Iio]

private theorem apRevenue_dirac_three_val :
    apRevenueAt (fun _ : Fin 1 => Measure.dirac (2 : ℝ)) 3 = 0 := by
  have hmem : (2 : ℝ) ∈ Iio (3 : ℝ) := by norm_num
  simp [apRevenueAt, leftCDF, Measure.real, Measure.dirac_apply' _ measurableSet_Iio, hmem]

#print axioms SharpOptCrosswalk.apRevenueAt_eq_integral
#print axioms SharpOptCrosswalk.isBayesianAdmissible_of_candidate
#print axioms SharpOptCrosswalk.revenue_mem_optimalSupportRevenueSet
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.isRegular_valueLaw
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.tailorLaw
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.revenue_le_extended_virtual_surplus
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.extended_regular_of_raw
#print axioms MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.jqTheorem1UpperMeasurable_of_upper

end MathlibExtTest.GameTheory.MechanismDesign.SharpAnonymousPricing.CoreBridge
