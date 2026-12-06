/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.NumberTheory.LazyCooleyTukeyButterfly

/-! Concrete word traces and a use of the generic correctness theorem. -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LazyCooleyTukeyButterfly

-- In this case the low words are 0 and 27, so their difference wraps modulo 32.
example : butterfly 32 7 6 27 13 16 = ⟨13, 13, 5, 18, 22⟩ := by decide

-- This branch subtracts 14 from X and deliberately keeps the residue 8, not 1.
example : butterfly 32 7 6 27 27 27 = ⟨13, 22, 8, 21, 19⟩ := by decide

-- At the adjustment threshold the first input reduces to zero.
example : butterfly 32 7 6 27 14 5 = ⟨0, 4, 2, 2, 12⟩ := by decide

-- Zero inputs give a zero product, and the second output represents zero by 2p.
example : butterfly 32 7 6 27 0 0 = ⟨0, 0, 0, 0, 14⟩ := by decide

example : Int.ModEq 7 ((butterfly 32 7 6 27 27 27).minus : ℤ) (27 - 6 * 27) := by
  obtain ⟨_, _, _, _, _, h⟩ := butterfly_correct (β := 32) (p := 7) (W := 6) (W' := 27)
    (X := 27) (Y := 27) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h

end Cslib.Algorithms.Lean.LazyCooleyTukeyButterfly
