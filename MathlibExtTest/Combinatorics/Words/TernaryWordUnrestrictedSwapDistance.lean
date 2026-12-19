/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TernaryWordUnrestrictedSwapDistance
public meta import MathlibExt.Combinatorics.Words.TernaryWordUnrestrictedSwapDistance

open ThreeSwap
#guard arc 0 1 == 1
#guard arc 1 0 == 2
example : Script 1 (id : Fin 3 → Fin 3) (Equiv.swap 0 2) := .move 0 2 (.done _)

private def cycle3 (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
example : IsLeast {k | Script k id cycle3} 2 := by
  have h := (distance id cycle3 (by decide)).1
  exact h
