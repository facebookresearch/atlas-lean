/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Physisorption.ModifiedKelvinEquation
import Mathlib.Tactic.NormNum

/-!
# Checks for the modified Kelvin equation

Use nonunit material constants to test the coefficients, and change both pore radius and
film thickness to distinguish effective-radius monotonicity from bare-radius monotonicity.
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.ModifiedKelvinEquation

-- The effective radius is 3; the numerator is -12 and the denominator is 24.
private theorem ratio_at_three : kelvinRelPressure 2 3 4 2 4 1 = Real.exp (-(1 / 2)) := by
  norm_num [kelvinRelPressure, kelvinLogRelPressure]

private theorem pressure_at_three : kelvinPressure 2 3 4 2 5 4 1 = 5 * Real.exp (-(1 / 2)) := by
  norm_num [kelvinPressure, kelvinRelPressure, kelvinLogRelPressure]

-- Compute the inverse from an independently specified ratio, then test both round-trips.
private theorem radius_at_exp_neg_half :
    kelvinEffectiveRadius 2 3 4 2 (Real.exp (-(1 / 2))) = 3 := by
  norm_num [kelvinEffectiveRadius, Real.log_exp]

private theorem pore_radius_roundTrip :
    1 + kelvinEffectiveRadius 2 3 4 2 (kelvinRelPressure 2 3 4 2 4 1) = 4 := by
  rw [ratio_at_three, radius_at_exp_neg_half]
  norm_num

private theorem relative_pressure_roundTrip :
    kelvinRelPressure 2 3 4 2 (1 + kelvinEffectiveRadius 2 3 4 2 (1 / 3)) 1 = 1 / 3 := by
  apply kelvinRelPressure_add_kelvinEffectiveRadius <;> norm_num [Set.mem_Ioo]

-- A smaller wall radius can give a higher pressure when its film is thinner: 5 - 1 > 6 - 4.
private theorem effective_radius_comparison :
    kelvinRelPressure 2 3 4 2 6 4 < kelvinRelPressure 2 3 4 2 5 1 := by
  apply kelvinRelPressure_lt_of_effectiveRadius_lt <;> norm_num

-- Independently check the bare-radius counterexample by comparing its exact exponents.
private theorem thicker_film_counterexample : (3 : ℝ) < 4 ∧ (4 : ℝ) - 3 < 3 - 1 ∧
    kelvinRelPressure 1 1 1 1 4 3 < kelvinRelPressure 1 1 1 1 3 1 := by
  norm_num [kelvinRelPressure, kelvinLogRelPressure, Real.exp_lt_exp]

end Domains.Chemistry.Physisorption.ModifiedKelvinEquation
