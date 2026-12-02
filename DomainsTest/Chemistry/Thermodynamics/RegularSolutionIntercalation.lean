/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

/-!
# Checks for the homogeneous regular solution

The midpoint and quarter-filling identities hold for arbitrary real parameters. The slope
signs assume positive thermal energy; physically `k_B > 0` and `T > 0`. All probes of the
chemical potential are at interior fillings.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

-- At half filling each mixing fraction is 1/2 and the interaction energy is Ω/4.
private theorem midpoint_values (Ω k_B T : ℝ) :
    regularSolutionFreeEnergy Ω k_B T (1 / 2) = Ω / 4 - k_B * T * Real.log 2 ∧
      regularSolutionChemPot Ω k_B T (1 / 2) = 0 :=
  ⟨freeEnergy_half Ω k_B T, chemPot_half Ω k_B T⟩

-- Exchange particles and vacancies away from the fixed point.
private theorem quarter_three_quarters (Ω k_B T : ℝ) :
    regularSolutionFreeEnergy Ω k_B T (1 / 4) = regularSolutionFreeEnergy Ω k_B T (3 / 4) := by
  convert (freeEnergy_one_sub Ω k_B T (1 / 4)).symm using 2
  norm_num

-- Below threshold the slope at half filling is both known exactly and strictly positive.
private theorem weak_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (regularSolutionChemPot (k_B * T) k_B T) (1 / 2) = 2 * k_B * T ∧
      0 < deriv (regularSolutionChemPot (k_B * T) k_B T) (1 / 2) := by
  rw [deriv_chemPot_half]
  constructor <;> linarith

-- At the threshold one zero slope is compatible with strict convexity on the whole interval.
private theorem critical_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (regularSolutionChemPot (2 * k_B * T) k_B T) (1 / 2) = 0 ∧
      StrictConvexOn ℝ (Set.Icc 0 1) (regularSolutionFreeEnergy (2 * k_B * T) k_B T) := by
  refine ⟨?_, strictConvexOn_freeEnergy_Icc hT le_rfl⟩
  rw [deriv_chemPot_half]
  ring

-- Above threshold the same filling witnesses negative curvature.
private theorem strong_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (regularSolutionChemPot (3 * k_B * T) k_B T) (1 / 2) = -2 * k_B * T ∧
      deriv (regularSolutionChemPot (3 * k_B * T) k_B T) (1 / 2) < 0 := by
  rw [deriv_chemPot_half]
  constructor <;> linarith

-- At three-quarter filling the ideal activity is three, not the filling fraction itself.
private theorem crowded_activity {k_B T : ℝ} (hT : 0 < k_B * T) :
    Real.exp (regularSolutionChemPot 0 k_B T (3 / 4) / (k_B * T)) = 3 := by
  rw [ideal_activity hT (by constructor <;> norm_num)]
  norm_num

end Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
