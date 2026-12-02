/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction

/-! # Circular-composition generating-function regressions -/

namespace MetaMathlibExt

-- For m = 1 the exponent is zero and there is no empty circular composition.
example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 1 0 n : ℚ)) =
      PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A))⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 1) (q := 0) (by decide)

-- The q = 0 and q = 1 branches for m = 2 differ by a factor of the part series.
example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 0 n : ℚ)) =
      PowerSeries.X * partSeries (setMultiplicity A) *
        PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A) ^ 2)⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 2) (q := 0) (by decide)

example (A : Set ℕ) [DecidablePred (· ∈ A)] :
    PowerSeries.mk (fun n => (circularCompositionCountMod (setMultiplicity A) 2 1 n : ℚ)) =
      PowerSeries.X * PowerSeries.derivative (R := ℚ) (partSeries (setMultiplicity A)) *
        (1 - partSeries (setMultiplicity A) ^ 2)⁻¹ := by
  simpa using
    circularCompositionCountMod_generatingFunction (A := A) (m := 2) (q := 1) (by decide)

-- The seven nonempty cut sets of a three-edge circle are all allowed for m = 1.
example : circularCompositionCountMod (setMultiplicity Set.univ) 1 0 3 = 7 := by
  decide +kernel

-- There are three choices of a single cut in a circle of length three.
example : circularCompositionCountMod (setMultiplicity ({0, 3} : Set ℕ)) 2 1 3 = 3 := by
  decide +kernel

example : circularCompositionCountMod (setMultiplicity ({0, 3} : Set ℕ)) 2 0 3 = 0 := by
  decide +kernel

end MetaMathlibExt
