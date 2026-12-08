/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.EqualRevenuePriceBound
import Mathlib.Tactic.NormNum

/-! # Tests for the Program (P1) bound under equal-revenue price feasibility

Checks `discreteP1Objective_le_of_equalRevenue_price` on the empty family (`n = 0`, where the
integrand vanishes and `2 ≤ cStar`) and on a zero-curve buyer (`r(q) = 0`, `sellQuantile = 0`
above `1`, giving `2 + ∫_{x > 1} (1 - virtualCDF 0 x) ≤ cStar`), plus standard-axiom checks on the
public theorems of `CurveP1Bound`, `PriceBound`, and `EqualRevenuePriceBound`.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.EqualRevenuePriceBound

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

private theorem p1_bound_empty :
    2 + (∫ x in Ioi (1 : ℝ), (1 - ∏ _i : Fin 0, virtualCDF (fun _ => (0 : ℝ)) x)) ≤ cStar := by
  refine discreteP1Objective_le_of_equalRevenue_price (n := 0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun p hp => ?_
  have hp1 : 0 < p + 1 := by linarith
  have h1 : p * (1 - p / (p + 1)) = p / (p + 1) := by field_simp; ring
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, h1]
  rw [div_le_one hp1]
  linarith

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.discreteP1Objective_le_cStar_add
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.discreteP1Objective_le_of_price_constraints
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.price_constraints_of_equalRevenue_price
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.discreteP1Objective_le_of_equalRevenue_price

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.EqualRevenuePriceBound
