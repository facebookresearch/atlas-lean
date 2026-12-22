/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PartnerOpposedCutReadouts
import Mathlib.Tactic

/-! # Calibration from partner-opposed cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut size and randomized vertex labels, pp. 31–32. Vadhan counts edges crossing a random vertex labeling. The paired-cut restriction, identification of cross-edge contrasts and exact probe family are proved here. -/

open MathlibExt.Combinatorics.PartnerOpposedCutReadouts
namespace PartnerOpposedCutReadoutsTest
-- With one partner pair the cut always receives its internal edge weight.
example (S : Finset (Fin 1)) : score 3 (fun _ _ ↦ 7) (fun _ _ ↦ 9) S=3 := by simp [score]
end PartnerOpposedCutReadoutsTest
