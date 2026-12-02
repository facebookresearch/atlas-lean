/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeightedFilePlacements

/-!
# Appending a column to a level-rook board

The last column is either empty or holds one cell whose level is unoccupied
by the placement on the preceding columns. This double-counting identity is
the basic recurrence for m-level rook polynomials.

Source: Barrese, Loehr, Remmel and Sagan, *m-Level rook placements*,
Theorem 2.1 (the column-by-column count).
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- Summing a function over level-rook placements after adjoining a column
of height `h` splits into the empty-column term and one term per available
row of the new column. No monotonicity of the board heights is required. -/
public theorem sum_levelRookPlacements_append (m : ℕ) (b : List ℕ) (h : ℕ)
    (v : Finset (ℕ × ℕ) → ℤ) :
    ∑ G ∈ levelRookPlacements m (b ++ [h]), v G =
      ∑ F ∈ levelRookPlacements m b,
        (v F + ∑ r ∈ (range h).filter (fun r => r / m ∉ F.image (fun c => c.2 / m)),
          v (insert (b.length, r) F)) := by
  classical
  let P (F : Finset (ℕ × ℕ)) := Set.InjOn (fun c : ℕ × ℕ => c.2 / m) (F : Set (ℕ × ℕ))
  have hsum (a : List ℕ) (w : Finset (ℕ × ℕ) → ℤ) :
      (∑ G ∈ levelRookPlacements m a, w G) =
        ∑ G ∈ filePlacements a, if P G then w G else 0 := by
    simp only [levelRookPlacements, sum_filter, card_image_iff, P]
  rw [hsum, sum_filePlacements_append, hsum]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro F hF
  have hnew (r : ℕ) : (b.length, r) ∉ F := by
    intro hc
    have hbF := (mem_filter.mp (show F ∈ filePlacements b from hF)).1
    have hcB := (mem_powerset.mp hbF) hc
    simp only [ferrersBoardCells, mem_filter, mem_product, mem_range] at hcB
    omega
  have hins (r : ℕ) : P (insert (b.length, r) F) ↔
      P F ∧ r / m ∉ F.image (fun c => c.2 / m) := by
    dsimp only [P]
    rw [coe_insert, Set.injOn_insert (hnew r)]
    simp only [mem_image, Set.mem_image, mem_coe]
  by_cases hPF : P F
  · simp only [ite_eq_left hPF]
    congr 1
    simp_rw [hins, hPF, true_and]
  · have hn (r : ℕ) : ¬P (insert (b.length, r) F) := fun hp => hPF ((hins r).mp hp).1
    simp [hPF, hn]

end

end MetaMathlibExt
