/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.VanDerWaerdenBoundaryValues

/-! Concrete instances of the boundary values and of attainment of the forcing number. -/

open MetaMathlibExt MetaMathlibExt.VanDerWaerdenQuantitative

namespace VanDerWaerdenBoundaryValuesTest

-- With no colors there is no coloring; the value is still the least positive size.
example : vanDerWaerdenNumber 0 1 = 1 := vanDerWaerdenNumber_length_one 0

example : vanDerWaerdenNumber 5 1 = 1 := vanDerWaerdenNumber_length_one 5

example : vanDerWaerdenNumber 1 4 = 4 := vanDerWaerdenNumber_one_color (by decide)

example : vanDerWaerdenNumber 3 2 = 4 := vanDerWaerdenNumber_length_two (by decide)

-- Two colors and two terms: the parity coloring has a monochromatic pair in `[0, 3)`.
example : HasProgression (fun n => (⟨n % 2, Nat.mod_lt n (by decide)⟩ : Fin 2)) 2 3 := by
  have h := (forcesProgression_iff 2 2 _).mp
    (forcesProgression_vanDerWaerdenNumber (r := 2) (k := 2) (by decide) (by decide))
  rw [vanDerWaerdenNumber_length_two (by decide)] at h
  exact h.2 _

-- Three colors and two terms: below the value `4`, some coloring of `[0, 3)` avoids every pair.
example : ∃ c : ℕ → Fin 3, ¬ HasProgression c 2 3 :=
  exists_avoiding_of_lt_number (by decide)
    (by rw [vanDerWaerdenNumber_length_two (by decide)]; decide)

-- Attainment for three colors and three terms, without knowing the value.
example : 0 < vanDerWaerdenNumber 3 3 :=
  ((forcesProgression_iff 3 3 _).mp
    (forcesProgression_vanDerWaerdenNumber (by decide) (by decide))).1

end VanDerWaerdenBoundaryValuesTest
