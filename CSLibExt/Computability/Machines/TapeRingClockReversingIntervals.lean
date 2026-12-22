/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Linear interval flips reversing a circular clock -/

@[expose] public section
namespace ReverseClock

/-- **A nonwrapping interval reversal reflects only the cells between its endpoints.**
Outside that inclusive interval the address is fixed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape cells. The reversal convention is local. Defined here. -/
def flip (l r i : Nat) := if l ≤ i ∧ i ≤ r then l+r-i else i

/-- **Only the full tape and its two end-truncated intervals reverse the direction of the clock.**
Number at least five cells from zero around a ring, with the wrap between the last
and the first. After conjugation by the chosen interval reversal each forward tick
must be a backward tick, including at the wrap. Both endpoints of the interval must
be genuine cells and in increasing order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape positions. The reversal classification is local. Proved here. -/
theorem classify (n l r : Nat) (size : 5 ≤ n) (ordered : l ≤ r) (last : r < n) :
    let next := fun i : Nat => if i+1=n then 0 else i+1
    let prev := fun i : Nat => if i=0 then n-1 else i-1
    (∀ i<n,flip l r (next i)=prev (flip l r i)) ↔
      (l=0 ∧ r=n-1) ∨ (l=1 ∧ r=n-1) ∨ (l=0 ∧ r=n-2) := by
  intro next prev
  constructor
  · intro eq
    have lo : l≤1 := by
      by_contra! h; have e := eq 0 (by omega)
      dsimp [next,prev,flip] at e; split_ifs at e <;> omega
    have hi : n-2≤r := by
      by_contra! h; have e := eq (n-2) (by omega)
      dsimp [next,prev,flip] at e; split_ifs at e <;> omega
    have ends : l=0 ∨ r=n-1 := by
      by_contra! bad; have e := eq (n-1) (by omega)
      dsimp [next,prev,flip] at e; split_ifs at e <;> omega
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) i h <;>
      dsimp [next,prev,flip] <;> split_ifs <;> omega

end ReverseClock
