/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EmptyRectangle
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Bounds on the actual strip enumeration

Count the column pairs and gap records of the executable search. These bounds concern
numbers of candidates, not the running time of sorting rationals or their bit complexity.
They do not depend on dimensions of a raster or on the area of the bounding rectangle.
-/

public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle

private theorem pair_union_card {α : Type*} [DecidableEq α] (l r : α) (s : Finset α) :
    (({l,r} : Finset α) ∪ s).card ≤ s.card + 2 := by
  have h := card_union_le ({l,r} : Finset α) s; have j := card_insert_le l ({r} : Finset α)
  simp only [card_singleton] at j; omega

/-- **At most two event columns beyond the input cardinality**, regardless of repeated
or out-of-range abscissas.

Source: finite-image and union cardinality bound proved here. -/
theorem card_columns_le (B P) : (columns B P).card ≤ P.card + 2 := by
  unfold columns; exact (pair_union_card ..).trans (Nat.add_le_add_right
    ((card_filter_le ..).trans card_image_le) _)

/-- **At most one more active gap than input points in any strip.** The gap list is
linear in point count for fixed walls, rather than quadratic in potential horizontal
side coordinates.

Source: adjacent-level count proved here. -/
theorem length_strip_le (B P l r) : (strip B P l r).length ≤ P.card + 1 := by
  rw [strip_length]; have k : (levels B P l r).card ≤ P.card + 2 := by
    unfold levels; apply (pair_union_card ..).trans; apply Nat.add_le_add_right
    exact (card_filter_le ..).trans (card_image_le.trans (card_filter_le ..))
  omega

/-- **Polynomial upper bounds for the actual numbers of strips and gap candidates.** If
there are `n` distinct input points, at most `(n+2)²` column pairs are examined and at
most `(n+2)²(n+1)` gap records are considered in all local maximizations together. Only
one winner per nonempty strip is passed to the final selection.

Source: size bounds derived directly from the enumerated lists here; not a runtime bound. -/
theorem enumeration_bound (B P) : (slabs B P).length ≤ (P.card+2)^2 ∧
    (((slabs B P).map (fun s => (strip B P s.1 s.2).length)).sum) ≤ (P.card+2)^2*(P.card+1) := by
  have count : (slabs B P).length ≤ (P.card+2)^2 := by
    let xs := (columns B P).sort
    change ((xs ×ˢ xs).filter _).length ≤ _
    apply (List.length_filter_le ..).trans
    rw [List.length_product]; simp only [xs,Finset.length_sort,pow_two]
    exact Nat.mul_le_mul (card_columns_le B P) (card_columns_le B P)
  refine ⟨count,?_⟩
  have bound (L : List (ℚ × ℚ)) : (L.map (fun s => (strip B P s.1 s.2).length)).sum ≤
      L.length * (P.card+1) := by
    induction L with
    | nil => simp
    | cons s L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
                     exact (Nat.add_le_add (length_strip_le B P ..) ih).trans_eq (Nat.add_comm ..)
  exact (bound _).trans (Nat.mul_le_mul_right _ count)

end Cslib.Algorithms.Lean.EmptyRectangle
