/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction

/-! # Even and odd numbers of parts when only size two is allowed -/

open MetaMathlibExt

example : compositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 1 2 = 1 ∧
    compositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 0 2 = 0 := by decide

example : compositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 0 4 = 1 ∧
    compositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 1 4 = 0 := by decide

example : circularCompositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 1 2 = 2 ∧
    circularCompositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 0 2 = 0 := by decide

example : circularCompositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 0 4 = 2 ∧
    circularCompositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 1 4 = 0 := by decide

example : PowerSeries.constantCoeff (PowerSeries.mk fun n =>
    (compositionCountMod (setMultiplicity ({2} : Set ℕ)) 2 0 n : ℚ)) = 1 := by
  rw [(compositionCountMod_two_generatingFunctions ({2} : Set ℕ) (q := 0) (by decide)).1]
  norm_num [partSeries]
