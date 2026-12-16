/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Alternating
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Model
public import Mathlib.Data.Nat.Bitwise

/-!
# The alternating cycles of a signed permutation

The breakpoint graph of a signed permutation has the black edges `{x, x ^^^ 1}` of the positions
of the unsigned image and the gray edges `{p, gray p}` joining the positions of the values
`2t` and `2t + 1`. The step `cycleStep` of `HannenhalliPevznerWanted` is `x ↦ gray (x ^^^ 1)`, so
that its orbits are those of the product of the two matchings (`cycleStep_eq`), and the number
`cycles` of the statement is half the number of its orbits with at least two points
(`two_mul_cycles_add_fix`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The black partner of a position: `x ^^^ 1`. -/
def blk (x : ℕ) : ℕ := x ^^^ 1

theorem blk_eq (x : ℕ) : blk x = if x % 2 = 0 then x + 1 else x - 1 := by
  unfold blk
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · simp only [h0, ↓reduceIte]
    exact Nat.xor_one_of_even (Nat.even_iff.mpr h0)
  · have : x % 2 ≠ 0 := by omega
    simp only [this, ↓reduceIte]
    exact Nat.xor_one_of_odd (Nat.odd_iff.mpr h1)

theorem blk_blk (x : ℕ) : blk (blk x) = x := by
  simp only [blk_eq]
  split_ifs <;> omega

theorem blk_ne (x : ℕ) : blk x ≠ x := by
  rw [blk_eq]; split_ifs <;> omega

theorem blk_lt {N : ℕ} (hN : N % 2 = 0) {x : ℕ} (hx : x < N) : blk x < N := by
  rw [blk_eq]; split_ifs <;> omega

theorem matching_blk {N : ℕ} (hN : N % 2 = 0) : Matching N blk :=
  ⟨fun _ hx => blk_lt hN hx, fun x _ => blk_blk x, fun x _ => blk_ne x⟩

/-- The gray partner of a position: the position of the value `img ^^^ 1`. -/
def gray (n : ℕ) (π : List ℤ) (p : ℕ) : ℕ := pos n π (blk (img n π p))

theorem cycleStep_eq (n : ℕ) (π : List ℤ) : cycleStep n π = sg (gray n π) blk := rfl

theorem matching_gray {n : ℕ} {π : List ℤ} (h : SValid n π) : Matching (2 * n + 2) (gray n π) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp e => ?_⟩
  · exact pos_lt h (blk_lt hN (img_lt h hp))
  · have h1 : blk (img n π p) < 2 * n + 2 := blk_lt hN (img_lt h hp)
    unfold gray
    rw [img_pos h h1, blk_blk, pos_img h hp]
  · unfold gray at e
    have := congrArg (img n π) e
    rw [img_pos h (blk_lt hN (img_lt h hp))] at this
    exact blk_ne _ this

theorem permOn_cycleStep {n : ℕ} {π : List ℤ} (h : SValid n π) :
    PermOn (2 * n + 2) (cycleStep n π) := by
  rw [cycleStep_eq]
  exact (matching_gray h).permOn (matching_blk (by omega))

/-- The orbit of `cycleStep` is the orbit `orb` of the general theory. -/
theorem orbit_eq (n : ℕ) (π : List ℤ) (x : ℕ) :
    orbit n π x = orb (cycleStep n π) (2 * n + 2) x := rfl

/-- The number of orbits of `cycleStep`, counting the fixed points. -/
noncomputable def numOrbits (n : ℕ) (π : List ℤ) : ℕ := nc (cycleStep n π) (2 * n + 2)

/-- The number of fixed points of `cycleStep`: the endpoints of the black edges that are gray. -/
noncomputable def fixCount (n : ℕ) (π : List ℤ) : ℕ := (fixPts (cycleStep n π) (2 * n + 2)).card

theorem even_numOrbits {n : ℕ} {π : List ℤ} (h : SValid n π) : Even (numOrbits n π) := by
  unfold numOrbits
  rw [cycleStep_eq]
  exact even_nc (matching_gray h) (matching_blk (by omega))

theorem even_fixCount {n : ℕ} {π : List ℤ} (h : SValid n π) : Even (fixCount n π) := by
  unfold fixCount
  rw [cycleStep_eq]
  exact even_fix (matching_gray h) (matching_blk (by omega))

/-- **The count of cycles of the statement.** The number `cycles` of alternating cycles that are
not adjacencies is half the number of orbits of `cycleStep` that are not fixed points: with the
fixed points, twice `cycles` is the number of orbits. -/
theorem two_mul_cycles_add_fix {n : ℕ} {π : List ℤ} (h : SValid n π) :
    2 * cycles n π + fixCount n π = numOrbits n π := by
  classical
  have hp := permOn_cycleStep h
  have h1 := hp.card_reps_two_add_fix
  have e : ((Finset.range (2 * n + 2)).filter fun x =>
      (∀ y ∈ orbit n π x, x ≤ y) ∧ 2 ≤ (orbit n π x).card) =
      (reps (cycleStep n π) (2 * n + 2)).filter fun x =>
        2 ≤ (orb (cycleStep n π) (2 * n + 2) x).card := by
    ext x
    simp only [Finset.mem_filter, mem_reps, Finset.mem_range]
    simp only [orbit_eq]
    tauto
  have hev1 := even_numOrbits h
  have hev2 := even_fixCount h
  unfold numOrbits fixCount at *
  unfold cycles
  rw [e]
  obtain ⟨a, ha⟩ := hev1
  obtain ⟨b, hb⟩ := hev2
  omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
