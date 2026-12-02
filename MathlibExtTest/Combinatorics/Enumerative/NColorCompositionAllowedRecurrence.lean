/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedRecurrence
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private theorem at_one : ccoAllowedZ 1 1 = 1 := by
  change ccoAllowedZ 1 ((1 : ℕ) : ℤ) = 1
  rw [ccoAllowedZ_natCast, ccoAllowed_one_eq_sum 1 (by decide)]
  decide

private theorem at_two : ccoAllowedZ 1 2 = 3 := by
  change ccoAllowedZ 1 ((2 : ℕ) : ℤ) = 3
  rw [ccoAllowedZ_natCast, ccoAllowed_one_eq_sum 2 (by decide)]
  decide

private theorem at_three : ccoAllowedZ 1 3 = 7 := by
  change ccoAllowedZ 1 ((3 : ℕ) : ℤ) = 7
  rw [ccoAllowedZ_natCast, ccoAllowed_one_eq_sum 3 (by decide)]
  decide

-- At n = 2 the zero-sized tail contributes the empty composition.
example : ccoAllowedZ 1 2 = ccoAllowedZ 1 (2 - 1) + ccoAllowedZ 1 (2 - 1) +
    ccoAllowedZ 1 (2 - 1 - 1) := by
  norm_num [at_two, at_one, ccoAllowedZ_zero]

-- At n = 3 all residual sizes are positive.
example : ccoAllowedZ 1 3 = ccoAllowedZ 1 (3 - 1) + ccoAllowedZ 1 (3 - 1) +
    ccoAllowedZ 1 (3 - 1 - 1) := by
  norm_num [at_three, at_two, at_one]

-- The printed range cannot include n = 1: the two sides are 1 and 2, respectively.
example : ccoAllowedZ 1 1 = 1 ∧
    ccoAllowedZ 1 (1 - 1) + ccoAllowedZ 1 (1 - 1) + ccoAllowedZ 1 (1 - 1 - 1) = 2 := by
  refine ⟨at_one, ?_⟩
  norm_num [ccoAllowedZ_zero, ccoAllowedZ_of_neg]

-- Client of the public theorem with a genuinely negative residual size.
example : ccoAllowedZ 2 2 = ccoAllowedZ 2 1 + 1 := by
  simpa [ccoAllowedZ_zero, ccoAllowedZ_of_neg] using
    ccoAllowedZ_recurrence 2 (by decide) 2 (by decide)
