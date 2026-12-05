/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ColoredCompositionDyckPathCount

namespace MetaMathlibExt

-- For one color, the two compositions are (1, 2) and (2, 1). The three paths are
-- UUDDUD, UUDUDD and UDUUDD. The two marking counts are therefore both six.
example :
    (3 : ℕ).choose (2 - 1) * coloredCompositionCount (fun _ => 1) 3 2 = 6 ∧
      2 * coloredDyckPathCount (fun _ => 1) 3 2 = 6 := by
  rw [coloredCompositionCount_one_three_two, coloredDyckPathCount_one_three_two]
  decide

-- A client of the identity can recover the marked composition count from the Dyck count.
example : (3 : ℕ).choose (2 - 1) * coloredCompositionCount (fun _ => 1) 3 2 = 6 := by
  rw [choose_mul_coloredCompositionCount_eq (fun _ => 1) (by decide) (by decide),
    coloredDyckPathCount_one_three_two]

end MetaMathlibExt
