/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.CommaDangerFinal

namespace MetaMathlibExt

-- Both forms of the carry boundary, and the zero last digit at the far endpoint.
example : 5 ∈ commaDangerFinalSet 3 1 := by decide
example : 5 ∉ commaDangerFinalSet 3 2 := by decide
example : 7 ∈ commaDangerFinalSet 3 2 := by decide
example : 9 ∉ commaDangerFinalSet 3 2 := by decide

-- The cutoff itself is a valid successor in the d = 1 interval.
example : IsCommaSucc 3 20 27 := by
  refine ⟨⟨1, by decide⟩, ?_, by decide, ?_⟩
  · unfold IsCommaCandidate
    decide
  · intro y hy
    change y.val < 1 at hy
    have h0 : y.val = 0 := by omega
    have he : y = (0 : Fin 3) := Fin.ext h0
    subst y
    unfold IsCommaCandidate
    decide

-- A previously defined member specializes the original theorem without changing its API.
example : IsCommaTerminal 3 22 ∨ ∀ m, IsCommaSucc 3 22 m → 27 ≤ m :=
  ((commaDanger_final_iff_mem (b := 3) (d := 1) (k := 3) (u := 5)
    (hb := by decide) (hd := by decide) (hdb := by decide) (hk := by decide)).mpr
      (by decide)).2.2

end MetaMathlibExt
