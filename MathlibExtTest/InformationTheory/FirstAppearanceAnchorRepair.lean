/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FirstAppearanceAnchorRepair
import Mathlib.Tactic

/-! # Ordered introduction of letters under substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, indexed words and substitution distance, pp. 132–134. Vadhan counts differing coordinates of a received word. The first-occurrence constraint and weighted anchor optimum are proved here. -/

open MathlibExt.InformationTheory.FirstAppearanceAnchorRepair
namespace FirstAppearanceAnchorRepairTest
-- Introducing the two letters at the two sites in order needs no edits.
example : anchored (id : Fin 2 → Fin 2) id := by
  exact ⟨strictMono_id,fun _ ↦ rfl,fun _ ↦ le_rfl⟩
end FirstAppearanceAnchorRepairTest
