/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FastVanDerWaerdenGameSmallSets

/-! # Examples of fast Maker strategies on small sets -/

namespace MetaMathlibExt.FastVanDerWaerdenGame

example : MakerWinsWithin ∅ 0 ∅ ∅ := by
  exact makerWinsWithin_card_of_card_le_three ∅ (by decide)

example : MakerWinsWithin {7} 1 ∅ ∅ := by
  exact makerWinsWithin_card_of_card_le_three {7} (by decide)

example : MakerWinsWithin {5, 11} 2 ∅ ∅ := by
  exact makerWinsWithin_card_of_card_le_three {5, 11} (by decide)

-- Unequal gaps and a nonzero least element exercise the scale and translation.
example : MakerWinsWithin {4, 6, 11} 3 ∅ ∅ := by
  exact makerWinsWithin_card_of_card_le_three {4, 6, 11} (by decide)

end MetaMathlibExt.FastVanDerWaerdenGame
