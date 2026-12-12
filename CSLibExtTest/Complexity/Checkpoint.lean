/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Checkpoint
meta import CSLibExt.Complexity.Checkpoint

/-! # Honest and forged checkpoints on a local machine with moving heads -/

open Cslib.Complexity.Checkpoint

-- Save two input bits, return to the first cell, then decide on the bit read there.
private def machine : Machine 3 where
  start := 0
  table s a v := if s = 0 then (1,a.getD false,some true,some true) else
    if s = 1 then (2,a.getD false,some false,some false) else
      (if v && a == some true then 3 else 4,v,none,none)
private def input (i : Fin 2) : Bool := i == 0
private abbrev Address := Fin 5 ⊕ Fin 3 ⊕ Fin 2 ⊕ Fin 2
private def record (label : Fin 5) : Address → Bool :=
  Sum.elim (· == label) (Sum.elim (· == 0) (Sum.elim (· == 0) (· == 0)))
private def honest (i : Fin 2) := record (if i = 0 then 2 else 3)
private def forged (i : Fin 2) (a : Address) := honest i a || (i == 0 && a == .inl 4)

#guard !(acceptsAt machine input 1 2)
#guard acceptsAt machine input 1 3
#guard !(acceptsAt machine (fun _ : Fin 2 => false) 1 4)
#guard (challenge machine input 1 2 honest 0).1
#guard (challenge machine input 1 2 honest 1).1
-- The extra one in the header decodes to the same label. Comparing every bit catches it.
#guard !(challenge machine input 1 2 forged 0).1
#guard (challenge machine input 1 2 forged 1).1
-- Checking only the final label would miss a false intermediate block.
#guard !(challenge machine input 1 2 (fun _ : Fin 2 => record 3) 0).1

private def stop : Machine 1 := ⟨0, fun _ _ b => (1,b,none,none)⟩
private def lastRecord (_ : Fin 1) : (Fin 3 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2) → Bool :=
  Sum.elim (· == 1) (Sum.elim (· == 0) (Sum.elim (· == 0) (fun _ => false)))
-- Even the all-zero universal selector names the unique segment, with a charged scan.
#guard (verifyBits stop (fun _ : Fin 1 => false) (by decide) lastRecord (fun _ => false)).1
#guard !(verifyBits stop (fun _ : Fin 1 => false) (by decide) (fun _ _ => false) (fun _ => true)).1
