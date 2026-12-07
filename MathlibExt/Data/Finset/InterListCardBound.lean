/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finset.Card

/-!
# Intersecting a finset with a list of finsets

For a finset `A` and a list `B` of finsets, `∑_{C ∈ B} |A ∩ C| ≤ |A ∩ ⋂ B| + (|B| - 1) |A|` (a
Bonferroni-type bound; the iterated intersection is computed as a left fold).

## Main declarations

* `Finset.sum_card_inter_le_card_foldl_inter_add`
-/

@[expose] public section

namespace Finset

/-- `∑_{C ∈ B} |A ∩ C| ≤ |B.foldl (· ∩ ·) A| + (B.length - 1) * |A|`. -/
theorem sum_card_inter_le_card_foldl_inter_add {α : Type*} [DecidableEq α] (A : Finset α)
    (B : List (Finset α)) :
    (B.map (fun C => (A ∩ C).card)).sum ≤
      (B.foldl (fun X C => X ∩ C) A).card +
        (B.length - 1) * A.card := by
  classical
  have pair_bound :
      ∀ {X Y : Finset α}, X ⊆ A → Y ⊆ A →
        X.card + Y.card ≤ (X ∩ Y).card + A.card := by
    intro X Y hX hY
    have hu : X ∪ Y ⊆ A := Finset.union_subset hX hY
    have hc : (X ∪ Y).card ≤ A.card := Finset.card_le_card hu
    calc
      X.card + Y.card =
          (X ∪ Y).card + (X ∩ Y).card :=
        (Finset.card_union_add_card_inter X Y).symm
      _ ≤ A.card + (X ∩ Y).card :=
        Nat.add_le_add_right hc _
      _ = (X ∩ Y).card + A.card := Nat.add_comm _ _
  have aux :
      ∀ (L : List (Finset α)) (X : Finset α), X ⊆ A →
        X.card + (L.map (fun C => (A ∩ C).card)).sum ≤
          (L.foldl (fun U C => U ∩ C) X).card +
            L.length * A.card := by
    intro L
    induction L with
    | nil =>
        intro X hX
        simp
    | cons C L ih =>
        intro X hX
        have hY : A ∩ C ⊆ A := Finset.inter_subset_left
        have hp := pair_bound hX hY
        have hinter : X ∩ (A ∩ C) = X ∩ C := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxX, hxAC⟩
            exact Finset.mem_inter.mpr
              ⟨hxX, (Finset.mem_inter.mp hxAC).2⟩
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxX, hxC⟩
            exact Finset.mem_inter.mpr
              ⟨hxX, Finset.mem_inter.mpr ⟨hX hxX, hxC⟩⟩
        rw [hinter] at hp
        have hsub : X ∩ C ⊆ A := by
          intro x hx
          exact hX (Finset.mem_inter.mp hx).1
        have ht := ih (X ∩ C) hsub
        change
          X.card + ((A ∩ C).card +
            (L.map (fun D => (A ∩ D).card)).sum) ≤
              (L.foldl (fun U D => U ∩ D) (X ∩ C)).card +
                (L.length + 1) * A.card
        calc
          X.card + ((A ∩ C).card +
              (L.map (fun D => (A ∩ D).card)).sum) =
              (X.card + (A ∩ C).card) +
                (L.map (fun D => (A ∩ D).card)).sum := by
                  omega
          _ ≤ ((X ∩ C).card + A.card) +
                (L.map (fun D => (A ∩ D).card)).sum :=
            Nat.add_le_add_right hp _
          _ = ((X ∩ C).card +
                (L.map (fun D => (A ∩ D).card)).sum) +
                  A.card := by
                    omega
          _ ≤ ((L.foldl (fun U D => U ∩ D) (X ∩ C)).card +
                L.length * A.card) + A.card :=
            Nat.add_le_add_right ht A.card
          _ = (L.foldl (fun U D => U ∩ D) (X ∩ C)).card +
                (L.length + 1) * A.card := by
                  simp [Nat.add_mul, Nat.add_assoc]
  cases B with
  | nil =>
      simp
  | cons C L =>
      change
        (A ∩ C).card +
            (L.map (fun D => (A ∩ D).card)).sum ≤
          (L.foldl (fun U D => U ∩ D) (A ∩ C)).card +
            L.length * A.card
      exact aux L (A ∩ C) Finset.inter_subset_left

end Finset
