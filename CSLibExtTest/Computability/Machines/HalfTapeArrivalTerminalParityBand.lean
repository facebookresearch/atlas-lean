/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.HalfTapeArrivalTerminalParityBand
public meta import CSLibExt.Computability.Machines.HalfTapeArrivalTerminalParityBand

open ArrivalBand
private def returns (i : Nat) := if i=2 then 1 else 0
private theorem base : legal 4 4 returns := ⟨le_rfl,rfl,by omega⟩
-- Reaching cell four records an arrival sequence permitting endpoint two, but not home.
example : (∃ d,legal 4 2 d ∧ ∀ i≤4,visits 2 d i=visits 4 returns i) ∧
    ¬∃ d,legal 4 0 d ∧ ∀ i≤4,visits 0 d i=visits 4 returns i := by
  constructor
  · apply (band 4 4 2 returns base (by decide) rfl).1.2; intro i lo hi parity
    have eq : i=2 := by omega
    subst i; decide
  · intro e; have z := (band 4 4 0 returns base (by decide) rfl).1.1 e 0 le_rfl (by decide) rfl
    exact (by decide : ¬0 < returns 0) z
