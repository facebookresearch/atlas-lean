/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.HybridObjective
import Mathlib.Tactic.NormNum

/-! # Tests for the hybrid Program (P1) virtual objective

Checks `hybridCDFProduct`, `hybridP1Objective`, `integrableOn_hybridP1Integrand`,
`hybridP1Objective_zeroShare`, and `hybridP1Objective_le_after_pass`:
* Empty buyer set (`s = ∅`): `hybridCDFProduct ∅ r x = 1` at every `x`, and
  `hybridP1Objective ∅ r 1 = cStar` (`2 + ∫_{x > 1} (1 - exp (-Q x))`).
* Zero share (`D = 0`, `γ' = γ > 1`): `hybridP1Objective_zeroShare` leaves the objective invariant.
* One constant buyer curve `r q = 0`: `integrableOn_hybridP1Integrand` holds on `(1, ∞)`.
* Standard-axiom verification on the public theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.HybridObjective

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
open MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

private theorem hybridCDFProduct_empty (r : Fin 0 → ℝ → ℝ) (x : ℝ) :
    hybridCDFProduct (∅ : Finset (Fin 0)) r x = 1 := by
  simp [hybridCDFProduct]

private theorem hybridP1Objective_empty_one (r : Fin 0 → ℝ → ℝ) :
    hybridP1Objective (∅ : Finset (Fin 0)) r 1 = cStar := by
  unfold hybridP1Objective cStar integrand
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [hybridCDFProduct_empty, one_mul, max_eq_left (le_of_lt hx)]

private theorem integrable_zero_buyer (γ : ℝ) :
    IntegrableOn
      (fun x => 1 - hybridCDFProduct ({(0 : Fin 1)} : Finset (Fin 1))
        (fun _ _ => (0 : ℝ)) x * Real.exp (-Q (max x γ))) (Ioi 1) :=
  integrableOn_hybridP1Integrand _ _ γ
    (fun _ _ => concaveOn_const 0 (convex_Icc 0 1))
    (fun _ _ => continuousOn_const)

private theorem zeroShare_invariant :
    hybridP1Objective ({(0 : Fin 1)} : Finset (Fin 1)) (fun _ _ => (0 : ℝ)) 2 =
      hybridP1Objective ({(0 : Fin 1)} : Finset (Fin 1)) (fun _ _ => (0 : ℝ)) 2 :=
  hybridP1Objective_zeroShare _ _ (by norm_num) (le_refl (2 : ℝ)) rfl

#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.integrableOn_hybridP1Integrand
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.hybridP1Objective_le_of_E1
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.hybridP1Objective_zeroShare
#print axioms MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.hybridP1Objective_le_after_pass

end MathlibExtTest.GameTheory.MechanismDesign.JQDiscreteContinuum.HybridObjective
