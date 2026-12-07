/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.OfflineMemoryChecking

namespace Cslib.Crypto.Protocols.OfflineMemoryChecking

private def init (_ : Unit) : ℕ := 0
private def addr {T : ℕ} (_ : Fin T) : Unit := ()

private def goodRead (i : Fin 2) : ℕ × ℕ := if i = 0 then (0, 0) else (1, 1)
private def writeOne (_ : Fin 2) : ℕ := 1
private def lastOne (_ : Unit) : ℕ × ℕ := (1, 2)

-- Initialize to zero, write one in step 1, then read one and write it back in step 2.
-- The two sides both contain ((),0,0), ((),1,1), and ((),1,2), once each.
example : Accepts init addr goodRead writeOne lastOne := by
  rw [accepts_iff_counts]
  simp_rw [← Multiset.count_add]
  rw [← Multiset.ext]
  decide

example : ¬ Accepts init addr (fun i : Fin 2 => if i = 0 then (7, 0) else (1, 1))
    writeOne lastOne := by
  intro h
  have hcount := ((accepts_iff_counts ..).mp h).2 ((), 7, 0)
  exact (by decide : ¬ 0 = 1) hcount

-- Even a balanced multiset is not enough when a read claims its own write timestamp.
example : ¬ Accepts init addr (fun _ : Fin 1 => (1, 1)) (fun _ => 1) (fun _ => (0, 0)) := by
  intro h
  have htime := ((accepts_iff_counts ..).mp h).1 0
  exact (by decide : ¬ (1 : ℕ) < 1) htime

/- Left: timestamps 0, 1, 1. Right: timestamps 0, 0, 1. The underlying sets agree, but the
multiplicities do not. -/
example : ¬ AcceptsLocal init addr (fun _ : Fin 2 => (0, 0)) (fun _ => 0) (fun _ => (0, 1)) := by
  intro h
  have hcount := (acceptsLocal_iff_counts ..).mp h ((), 0, 0)
  exact (by decide : ¬ 1 = 2) hcount

-- The paired local-clock accesses are 1→2 (timestamps 1→2) then 0→1 (0→1). They balance as
-- bags, but the first read can only get its value from the second access.
private def reversedRead (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 1) else (0, 0)
private def reversedWrite (i : Fin 2) : ℕ := if i = 0 then 2 else 1
private def lastTwo (_ : Unit) : ℕ × ℕ := (2, 2)

example : AcceptsLocal init addr reversedRead reversedWrite lastTwo := by
  rw [acceptsLocal_iff_counts]
  simp_rw [← Multiset.count_add]
  rw [← Multiset.ext]
  decide

example : ¬ Accepts init addr reversedRead reversedWrite lastTwo := by
  intro h
  have htime := ((accepts_iff_counts ..).mp h).1 0
  exact (by decide : ¬ (1 : ℕ) < 1) htime

-- The local checker supports multiple addresses and allows any interleaving of the accesses.
-- This trace reads true, false, true from the cells indexed by those two Bool values.
private def cell (i : Fin 3) : Bool := i ≠ 1
private def roRead (i : Fin 3) : Bool × ℕ := (cell i, if i = 2 then 1 else 0)
private def roFinal (a : Bool) : Bool × ℕ := (a, if a then 2 else 1)

private theorem accepts_readOnly : AcceptsLocal id cell roRead (fun i => (roRead i).1) roFinal := by
  rw [acceptsLocal_iff_counts]
  simp_rw [← Multiset.count_add]
  rw [← Multiset.ext]
  decide

-- Client: extract the value guarantee for the second access from a checked read-only trace.
example : (roRead 1).1 = false := (readOnly_values accepts_readOnly).1 1

example : Accepts init addr (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun _ => (0, 0)) := by
  rw [accepts_iff_counts]
  simp_rw [← Multiset.count_add]
  rw [← Multiset.ext]
  decide

end Cslib.Crypto.Protocols.OfflineMemoryChecking
