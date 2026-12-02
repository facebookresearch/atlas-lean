/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticTwoDigitFormula

namespace MetaMathlibExt

private theorem prefix_entry {k : ℕ} {b : Bool} (hk : k < 16)
    (hb : ([false, true, true, false, false, true, true, false, true, false, false, true, true,
      false, false, true] : List Bool)[k]? = some b) : metaAutomaticTwo k = b := by
  have h := congrArg (fun terms : List Bool => terms[k]?) metaAutomaticTwo_small
  change ((List.range 16).map metaAutomaticTwo)[k]? = _ at h
  rw [List.getElem?_map, List.getElem?_range hk, hb] at h
  exact Option.some.inj h

example : metaAutomaticTwo 0 = false := prefix_entry (by decide) (by decide)

-- 26 = 122₄: the retained bits contribute 1, 1, and 1 from low to high.
example : metaAutomaticTwo 26 = true := by
  have h6 : metaAutomaticTwo 6 = true := prefix_entry (by decide) (by decide)
  have h12 : metaAutomaticTwo 12 = true := prefix_entry (by decide) (by decide)
  simpa [h6, h12] using (metaAutomaticTwo_rec 6).2.2.1

-- 36 = 210₄: the mask discards both nonzero bits.
example : metaAutomaticTwo 36 = false := by
  have h4 : metaAutomaticTwo 4 = false := prefix_entry (by decide) (by decide)
  have h9 : metaAutomaticTwo 9 = false := prefix_entry (by decide) (by decide)
  have h18 : metaAutomaticTwo 18 = false := by
    simpa [h4, h9] using (metaAutomaticTwo_rec 4).2.2.1
  simpa [h9, h18] using (metaAutomaticTwo_rec 9).1 (by decide)

-- A client can compute the same results by evaluating the digit sums.
example : metaAutomaticTwo 26 = true ∧ metaAutomaticTwo 36 = false := by
  rw [metaAutomaticTwo_digit_formula 26, metaAutomaticTwo_digit_formula 36]
  decide

end MetaMathlibExt
