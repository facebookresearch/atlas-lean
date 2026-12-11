/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCrossing

/-!
# Crossings of a closed lattice walk with vertical lines

The vertical counterpart of
`MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCrossing`:
a closed lattice walk crosses each vertical line `x = m + 1/2` an even number of times.

## Main definitions

* `StatMech.Onsager.WalkCrossingV.vertColCross`: the number of horizontal steps crossing the line
  `x = m + 1/2`.

## Main results

* `StatMech.Onsager.WalkCrossingV.vertColCross_even`: this number is even for a closed walk.
-/

@[expose] public section

namespace StatMech.Onsager.WalkCrossingV

open Finset StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind StatMech.Onsager.WalkCrossing

variable {n : ℕ} [NeZero n]

/-- A step changes the `x`-coordinate by `0` or `±1`. -/
theorem fst_step_bound (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (k : Fin n) :
    (pos d (k + 1)).1 = (pos d k).1 ∨ (pos d (k + 1)).1 = (pos d k).1 + 1 ∨
      (pos d (k + 1)).1 = (pos d k).1 - 1 := by
  have h := stepOf_fst (d k)
  rw [fst_step d hclosed k]; omega

/-- The number of horizontal steps of the walk crossing the vertical line `x = m + 1/2`. -/
def vertColCross (d : Fin n → Fin 4) (m : ℤ) : ℕ :=
  (Finset.univ.filter (fun k : Fin n =>
    isHorizEdge (d k) ∧ min ((pos d k).1) ((pos d (k + 1)).1) = m)).card

/-- A walk crosses the line `x = m + 1/2` to the right as often as to the left. -/
theorem leftRight_card_eq (d : Fin n → Fin 4) (m : ℤ) :
    (Finset.univ.filter
        (fun k : Fin n => (pos d k).1 ≤ m ∧ m + 1 ≤ (pos d (k + 1)).1)).card
      = (Finset.univ.filter
        (fun k : Fin n => m + 1 ≤ (pos d k).1 ∧ (pos d (k + 1)).1 ≤ m)).card := by
  classical
  set g : Fin n → ℤ := fun k => if m + 1 ≤ (pos d k).1 then (1 : ℤ) else 0 with hg
  have hshift : (∑ k : Fin n, g (k + 1)) = ∑ k, g k :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) g
  have htel : (∑ k : Fin n, (g (k + 1) - g k)) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hper : ∀ k : Fin n, g (k + 1) - g k
      = (if ((pos d k).1 ≤ m ∧ m + 1 ≤ (pos d (k + 1)).1) then (1 : ℤ) else 0)
        - (if (m + 1 ≤ (pos d k).1 ∧ (pos d (k + 1)).1 ≤ m) then (1 : ℤ) else 0) := by
    intro k
    simp only [hg]
    split_ifs <;> omega
  have hsum : (∑ k : Fin n,
        ((if ((pos d k).1 ≤ m ∧ m + 1 ≤ (pos d (k + 1)).1) then (1 : ℤ) else 0)
          - (if (m + 1 ≤ (pos d k).1 ∧ (pos d (k + 1)).1 ≤ m) then (1 : ℤ) else 0))) = 0 := by
    have hcong : (∑ k : Fin n,
        ((if ((pos d k).1 ≤ m ∧ m + 1 ≤ (pos d (k + 1)).1) then (1 : ℤ) else 0)
          - (if (m + 1 ≤ (pos d k).1 ∧ (pos d (k + 1)).1 ≤ m) then (1 : ℤ) else 0)))
        = ∑ k : Fin n, (g (k + 1) - g k) :=
      Finset.sum_congr rfl (fun k _ => (hper k).symm)
    rw [hcong]; exact htel
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_eq_zero] at hsum
  exact_mod_cast hsum

/-- A closed walk crosses each vertical line `x = m + 1/2` an even number of times. -/
theorem vertColCross_even (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (m : ℤ) :
    Even (vertColCross d m) := by
  -- Turning every step a quarter turn counterclockwise maps `x`-coordinates to
  -- `y`-coordinates and horizontal steps to vertical ones, so this is `fullLineCross_even`.
  set d' : Fin n → Fin 4 := fun i => d i + 1 with hd'
  have hstep : ∀ w : Fin 4, stepOf (w + 1) = (-(stepOf w).2, (stepOf w).1) := by decide
  have hsum : ∀ s : Finset (Fin n), ∑ i ∈ s, stepOf (d' i)
      = (-(∑ i ∈ s, stepOf (d i)).2, (∑ i ∈ s, stepOf (d i)).1) := by
    intro s
    ext
    · change AddMonoidHom.fst ℤ ℤ _ = -AddMonoidHom.snd ℤ ℤ _
      simp [map_sum, hd', hstep]
    · change AddMonoidHom.snd ℤ ℤ _ = AddMonoidHom.fst ℤ ℤ _
      simp [map_sum, hd', hstep]
  have hclosed' : ∑ i, stepOf (d' i) = 0 := by rw [hsum, hclosed]; rfl
  have hpos : ∀ k, (pos d' k).2 = (pos d k).1 := fun k =>
    congrArg Prod.snd (hsum (Finset.univ.filter (· < k)))
  have hvert : ∀ k, isVertEdge (d' k) ↔ isHorizEdge (d k) := fun k =>
    (by decide : ∀ w : Fin 4, isVertEdge (w + 1) ↔ isHorizEdge w) (d k)
  have hcross : vertColCross d m = fullLineCross d' m := by
    simp only [vertColCross, fullLineCross, hpos, hvert]
  rw [hcross]
  exact fullLineCross_even d' hclosed' m

end StatMech.Onsager.WalkCrossingV
