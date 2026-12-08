/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsArndtCompositionCountEqAlternatingSumAndRecurrence

/-!
# Tests for the alternating sum and recurrence for Arndt compositions

The alternating sum on two and three parts (with cancellation), the vanishing case below the
threshold `m + ⌊m/2⌋ ≤ n`, and the recurrence computing `a(6, 3)` from smaller weights.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace ArndtCompositionsGeneratingFunctionsArndtCompositionCountEqAlternatingSumAndRecurrence

open MetaMathlibExt

-- Two parts, four alternating terms with cancellation: `a(6, 2) = -1 + 2 - 3 + 4 = 2`.
example : (arndtCompositionCount (fun _ => True) 6 2 : ℤ) = 2 := by
  rw [arndtCompositionCount_eq_alternating_sum_and_recurrence.1 6 2]
  decide

-- Three parts, three alternating terms: `a(6, 3) = 1 - 3 + 6 = 4`.
example : (arndtCompositionCount (fun _ => True) 6 3 : ℤ) = 4 := by
  rw [arndtCompositionCount_eq_alternating_sum_and_recurrence.1 6 3]
  decide

-- Below the threshold `m + ⌊m/2⌋ ≤ n` there is no Arndt composition.
example : arndtCompositionCount (fun _ => True) 5 4 = 0 := by
  have h := arndtCompositionCount_eq_alternating_sum_and_recurrence.1 5 4
  norm_num at h
  exact h

-- The recurrence computes `a(6, 3)` from smaller weights: `4 = 2 + 1 - 0 + 1`.
example : arndtCompositionCount (fun _ => True) 6 3 = 4 := by
  have h := arndtCompositionCount_eq_alternating_sum_and_recurrence.2 6 3 (by norm_num)
    (by norm_num)
  norm_num at h
  have e1 : arndtCompositionCount (fun _ => True) 5 3 = 2 := by decide
  have e2 : arndtCompositionCount (fun _ => True) 4 3 = 1 := by decide
  have e3 : arndtCompositionCount (fun _ => True) 3 3 = 0 := by decide
  have e4 : arndtCompositionCount (fun _ => True) 3 1 = 1 := by decide
  omega

end ArndtCompositionsGeneratingFunctionsArndtCompositionCountEqAlternatingSumAndRecurrence
end MathlibExtTest.Combinatorics.Enumerative
