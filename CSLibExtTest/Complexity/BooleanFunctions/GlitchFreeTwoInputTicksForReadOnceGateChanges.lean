/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.GlitchFreeTwoInputTicksForReadOnceGateChanges
meta import CSLibExt.Complexity.BooleanFunctions.GlitchFreeTwoInputTicksForReadOnceGateChanges

import Mathlib.Tactic
open CleanWires

private def xor2 := Tree.gate xor (.bit false true) (.bit false true)
example : locks xor2 = 1 := by decide

-- With fan-out, the same bit is read by both of its neighboring XOR gates. A clean
-- intermediate value on every such monitor forces all input bits to be equal.
example {n : ℕ} (x : Fin (n+1) → Bool)
    (noPulse : ∀ i : Fin n, xor (x i.castSucc) (x i.succ) = false) : ∀ i, x i = x 0 := by
  intro i; induction i using Fin.induction with
  | zero => rfl
  | succ j ih => have eq := noPulse j; cases a:x j.castSucc <;> cases b:x j.succ <;> simp_all
