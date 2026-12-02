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

The midpoint and quarter-filling identities hold for arbitrary real parameters. The endpoint
check concerns the totalized formula, not physical potentials. The slope signs and the ideal
case assume positive thermal energy; physically `k_B > 0` and `T > 0`.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

-- The totalized formula takes opposite values at the empty and full host.
private theorem totalized_endpoints (Ω k_B T : ℝ) :
    chemPot Ω k_B T 0 = Ω ∧ chemPot Ω k_B T 1 = -Ω := by
  have h0 : chemPot Ω k_B T 0 = Ω := by simp [chemPot]
  exact ⟨h0, by simpa only [sub_zero, h0] using chemPot_one_sub Ω k_B T 0⟩

-- At half filling each mixing fraction is 1/2 and the interaction energy is Ω/4.
private theorem midpoint_values (Ω k_B T : ℝ) :
    freeEnergy Ω k_B T (1 / 2) = Ω / 4 - k_B * T * Real.log 2 ∧
      chemPot Ω k_B T (1 / 2) = 0 :=
  ⟨freeEnergy_half Ω k_B T, chemPot_half Ω k_B T⟩

-- Exchange particles and vacancies away from the fixed point.
private theorem quarter_three_quarters (Ω k_B T : ℝ) :
    freeEnergy Ω k_B T (1 / 4) = freeEnergy Ω k_B T (3 / 4) := by
  convert (freeEnergy_one_sub Ω k_B T (1 / 4)).symm using 2
  norm_num

-- With Ω = 0 the general threshold results give strictness on the interior.
private theorem ideal_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    StrictMonoOn (chemPot 0 k_B T) (Set.Ioo 0 1) ∧
      StrictConvexOn ℝ (Set.Ioo 0 1) (freeEnergy 0 k_B T) := by
  have hΩ : (0 : ℝ) ≤ 2 * k_B * T := by linarith
  exact ⟨strictMonoOn_chemPot hT hΩ,
    (strictConvexOn_freeEnergy_Icc hT hΩ).subset Set.Ioo_subset_Icc_self (convex_Ioo 0 1)⟩

-- Below threshold the slope at half filling is both known exactly and strictly positive.
private theorem weak_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (chemPot (k_B * T) k_B T) (1 / 2) = 2 * k_B * T ∧
      0 < deriv (chemPot (k_B * T) k_B T) (1 / 2) := by
  rw [deriv_chemPot_half]
  constructor <;> linarith

-- At the threshold one zero slope is compatible with strict convexity on the whole interval.
private theorem critical_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (chemPot (2 * k_B * T) k_B T) (1 / 2) = 0 ∧
      StrictConvexOn ℝ (Set.Icc 0 1) (freeEnergy (2 * k_B * T) k_B T) := by
  refine ⟨?_, strictConvexOn_freeEnergy_Icc hT le_rfl⟩
  rw [deriv_chemPot_half]
  ring

-- Above threshold the same filling witnesses negative curvature.
private theorem strong_interaction {k_B T : ℝ} (hT : 0 < k_B * T) :
    deriv (chemPot (3 * k_B * T) k_B T) (1 / 2) = -2 * k_B * T ∧
      deriv (chemPot (3 * k_B * T) k_B T) (1 / 2) < 0 := by
  rw [deriv_chemPot_half]
  constructor <;> linarith

-- At three-quarter filling the ideal activity is three, not the filling fraction itself.
private theorem crowded_activity {k_B T : ℝ} (hT : 0 < k_B * T) :
    Real.exp (chemPot 0 k_B T (3 / 4) / (k_B * T)) = 3 := by
  rw [ideal_activity hT (by constructor <;> norm_num)]
  norm_num

end Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
