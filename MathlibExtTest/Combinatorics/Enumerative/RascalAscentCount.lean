/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RascalAscentCount
import MathlibExt.Combinatorics.Enumerative.RascalAscentEnumeration

namespace MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted

-- For length four and one ascent the words are 0100, 0110, and 0111.
example : apkCard (3 + 1) 1 = 3 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- For length four and two ascents the words are 0120, 0121, and 0122.
example : apkCard (3 + 1) 2 = 3 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- The two ends of the row consist of 0000 and 0123 respectively.
example : apkCard (3 + 1) 0 = 1 := by
  rw [apkCard_succ_eq_card_image]
  decide

example : apkCard (3 + 1) 3 = 1 := by
  rw [apkCard_succ_eq_card_image]
  decide

-- Four letters cannot have four ascents.
example : apkCard (3 + 1) 4 = 0 := by
  rw [apkCard_succ_eq_card_image]
  decide

example : (apkCard 4 2 : ℤ) = rascalZ 3 2 := apkCard_succ_eq_rascalZ 3 2

end MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted
