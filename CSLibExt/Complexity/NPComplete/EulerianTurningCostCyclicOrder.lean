/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fin.Basic

/-!
# Cyclic orders for the turning-cost construction

The variable and apex constructions use the same next and previous positions on a finite cyclic
order, and the same two alternating pairings. The pairing selects the direction by parity.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/- The next position in a cyclic order, wrapping from the last position to zero. -/
def junctionRingNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩

/- The previous position in a cyclic order, wrapping from zero to the last position. -/
def junctionRingPrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by have := i.isLt; split <;> omega⟩

@[simp]
theorem junctionRingNext_prev {n : ℕ} (i : Fin n) :
    junctionRingNext (junctionRingPrev i) = i := by
  have hi := i.isLt
  apply Fin.ext
  simp only [junctionRingNext, junctionRingPrev]
  split <;> split <;> omega

@[simp]
theorem junctionRingPrev_next {n : ℕ} (i : Fin n) :
    junctionRingPrev (junctionRingNext i) = i := by
  have hi := i.isLt
  apply Fin.ext
  simp only [junctionRingNext, junctionRingPrev]
  split <;> split <;> omega

/- A cyclic order with at least two positions has no self-successor. -/
theorem junctionRingNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    junctionRingNext i ≠ i := by
  have hi := i.isLt
  intro h
  have hval := congrArg Fin.val h
  simp only [junctionRingNext] at hval
  split at hval <;> omega

/- The parity of a position in the cyclic order. -/
def evenCyclicSlot {n : ℕ} (i : Fin n) : Bool := i.val % 2 == 0

/-- **Alternating matching on an even cyclic order.**
In the unshifted state pair each even position with its successor, and in the shifted
state pair each odd position with its successor. On an even order these are perfect matchings.

Source: introduced here. -/
def alternatingCyclicMate {n : ℕ} (shift : Bool) (i : Fin n) : Fin n :=
  if evenCyclicSlot i = !shift then junctionRingNext i else junctionRingPrev i

/- The successor flips parity when the order has even size. -/
theorem evenCyclicSlot_next {n : ℕ} (hn : Even n) (i : Fin n) :
    evenCyclicSlot (junctionRingNext i) = !evenCyclicSlot i := by
  have hi := i.isLt
  obtain ⟨k, hk⟩ := hn
  unfold evenCyclicSlot
  change ((if i.val + 1 < n then i.val + 1 else 0) % 2 == 0) = !(i.val % 2 == 0)
  split
  · by_cases he : i.val % 2 = 0
    · have hs : (i.val + 1) % 2 ≠ 0 := by omega
      simp [he, hs]
    · have hs : (i.val + 1) % 2 = 0 := by omega
      simp [he, hs]
  · have he : i.val % 2 ≠ 0 := by omega
    simp [he]

/- The predecessor also flips parity on an even order. -/
theorem evenCyclicSlot_prev {n : ℕ} (hn : Even n) (i : Fin n) :
    evenCyclicSlot (junctionRingPrev i) = !evenCyclicSlot i := by
  have h := evenCyclicSlot_next hn (junctionRingPrev i)
  rw [junctionRingNext_prev] at h
  rw [h, Bool.not_not]

/-- **Following an alternating cyclic mate twice returns the original position.**
On an even cyclic order, following the matching twice returns the original position.

Source: derived here. -/
theorem alternatingCyclicMate_involutive {n : ℕ} (hn : Even n) (shift : Bool) :
    Function.Involutive (@alternatingCyclicMate n shift) := by
  intro i
  unfold alternatingCyclicMate
  by_cases hi : evenCyclicSlot i = !shift
  · rw [ite_eq_left hi]
    have h : evenCyclicSlot (junctionRingNext i) ≠ !shift := by
      rw [evenCyclicSlot_next hn, hi, Bool.not_not]
      cases shift <;> decide
    rw [ite_eq_right h, junctionRingPrev_next]
  · rw [ite_eq_right hi]
    have h : evenCyclicSlot i = shift := by
      cases shift <;> cases h' : evenCyclicSlot i <;> simp_all
    rw [ite_eq_left (by rw [evenCyclicSlot_prev hn, h]), junctionRingNext_prev]

/- Neither matching fixes a position of an order of size at least two. -/
theorem alternatingCyclicMate_ne_self {n : ℕ} (hn : 2 ≤ n) (shift : Bool) (i : Fin n) :
    alternatingCyclicMate shift i ≠ i := by
  unfold alternatingCyclicMate
  split
  · exact junctionRingNext_ne_self hn i
  · intro h
    exact junctionRingNext_ne_self hn i ((congrArg junctionRingNext h).symm.trans
      (junctionRingNext_prev i))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
