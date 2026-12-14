/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Exchange
import Mathlib.Algebra.Order.Field.Rat
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing.Exchange

/-! Either exchange direction can be strictly cheaper, depending on delivered unit price. -/

namespace Cslib.Algorithms.Lean.LotSizing.TestsExchange

private def check : IO Unit := do
  let b : Lot ℚ := ⟨⟨1,0,1,0⟩,[]⟩
  let p : Period ℚ := ⟨2,0,5,0⟩
  unless (b.grow p).bill 0 == 3 && b.bill 1 + charge p 1 0 == 7 do
    throw (IO.userError "backward purchase shift")
  let expensive : Lot ℚ := ⟨p,[]⟩; let cheap := b.first
  unless expensive.bill 0 + (Lot.mk cheap []).bill 0 < (expensive.grow cheap).bill 0 do
    throw (IO.userError "forward purchase shift")
#eval check

end Cslib.Algorithms.Lean.LotSizing.TestsExchange
