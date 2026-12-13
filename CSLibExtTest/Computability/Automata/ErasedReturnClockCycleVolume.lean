/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ErasedReturnClockCycleVolume
public meta import CSLibExt.Computability.Automata.ErasedReturnClockCycleVolume

import Mathlib.Tactic
open ClockHole
private def a (i j : Nat) : ℤ := if (i,j)=(0,0) ∨ (i,j)=(1,1) then 6 else 0
private def b (i j : Nat) : ℤ := if (i,j)=(0,1) ∨ (i,j)=(1,0) then 6 else 0
#guard panel a 1 1 != panel b 1 1 && panel a 1 2 == panel b 1 2 && panel a 2 2 == 12
-- Even two neighboring holes cannot lose a reading on a grid with population below twelve.
example (f g : Nat → Nat → ℤ) (vf : ∀ i j,0≤f i j ∧ 2^i*3^j ∣ f i j)
    (vg : ∀ i j,0≤g i j ∧ 2^i*3^j ∣ g i j) (bound : panel f 3 2<12)
    (ok : ∀ i j, (i,j) ∉ ({(1,1),(2,1)} : Finset (Nat × Nat)) → panel f i j=panel g i j) :
    ∀ i j,panel f i j=panel g i j := by
  intro i j; by_contra fail
  obtain ⟨z,m,h⟩ := mask 2 3 3 2 {(1,1),(2,1)} (by decide) f g vf vg ok ⟨i,j,fail⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl <;> norm_num at h <;> omega
