/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite relation covers

This counting proof is promoted from this repository's FormalizedPapers formalization
`FormalizedPapers.TheoreticalComputerScience.MoserScheder2010.Derandomization.Algorithm`
of Robin A. Moser and Dominik Scheder's *A Full Derandomization of Schöning's k-SAT Algorithm*
(arXiv:1008.4067).
-/

open scoped BigOperators

namespace Finset

/-- Suppose every `x : X` is related by `R` to at least `v` elements of `Y`.
If `card X * (card Y - v) ^ m < card Y ^ m`, there is a finset of at most `m` elements of
`Y` containing a related element for every `x`. The proof counts tuples that miss some `x`
and takes the image of a tuple outside that union. -/
public theorem exists_relation_cover_of_card_mul_pow_lt {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) [DecidableRel R] (v m : ℕ)
    (hv : ∀ x, v ≤ (univ.filter (R x)).card)
    (hm : Fintype.card X * (Fintype.card Y - v) ^ m < Fintype.card Y ^ m) :
    ∃ C : Finset Y, C.card ≤ m ∧ ∀ x, ∃ y ∈ C, R x y := by
  classical
  let bad (x : X) : Finset (Fin m → Y) :=
    Fintype.piFinset (fun _ => univ.filter (fun y => ¬ R x y))
  have hbad (x : X) : (bad x).card ≤ (Fintype.card Y - v) ^ m := by
    have hcard : (univ.filter (fun y => ¬ R x y)).card ≤ Fintype.card Y - v := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset Y)) (R x)
      have := hv x
      rw [card_univ] at h
      omega
    simp only [bad, Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left hcard m
  have hunion : (univ.biUnion bad).card < (univ : Finset (Fin m → Y)).card := by
    calc
      (univ.biUnion bad).card ≤ ∑ x, (bad x).card := card_biUnion_le
      _ ≤ ∑ _ : X, (Fintype.card Y - v) ^ m := sum_le_sum (fun x _ => hbad x)
      _ = Fintype.card X * (Fintype.card Y - v) ^ m := by simp
      _ < Fintype.card Y ^ m := hm
      _ = (univ : Finset (Fin m → Y)).card := by simp
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hunion
  refine ⟨univ.image w, card_image_le.trans (by simp), ?_⟩
  intro x
  by_contra hn
  apply hw
  refine mem_biUnion.mpr ⟨x, mem_univ x, ?_⟩
  simp only [bad, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
  intro i hRi
  exact hn ⟨w i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, hRi⟩

end Finset
