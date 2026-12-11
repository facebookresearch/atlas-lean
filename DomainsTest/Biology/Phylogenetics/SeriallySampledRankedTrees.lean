/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.SeriallySampledRankedTrees

/-! # Boundary cases and labeled witnesses for serially sampled histories -/

@[expose] public section

open Finset MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.Phylogenetics.SeriallySampledRankedTrees

namespace DomainsTest.Biology.Phylogenetics.SeriallySampledRankedTrees

example : Nat.card (History false [] 1) = 1 ∧ Nat.card (History true [] 4) = 18 := by
  simp only [card_single_epoch]
  decide

-- The single labeled root is represented by the empty merger history, also with ancestors allowed.
example : Nat.card (History true [] 1) = 1 :=
  (card_single_epoch true 1).trans (by decide)

example : Nat.card (Matching 1 2 2) = 0 ∧ Nat.card (Matching 3 3 3) = 6 := by
  simp only [card_matching]
  decide

-- Three one-sample epochs exercise recursion past the first boundary.
example : Nat.card (History false [1, 1] 1) = 4 ∧ Nat.card (History true [1, 1] 1) = 9 := by
  simp only [card_ordinary, card_sampled_ancestors, card_single_epoch]
  decide

private abbrev Both := (univ : Finset (Fin 2))

private def first : ↥Both := ⟨0, mem_univ _⟩
private def second : ↥Both := ⟨1, mem_univ _⟩

private def rootMerge : RankedHistory 2 := fun _ => ⟨univ, by simp⟩

-- The younger labels C,D survive to the older epoch without merging. Both older samples A,B
-- are unary. The only remaining merger creates the root above A and B.
private def twoTree (assignment : ↥Both ≃ ↥Both) : History true [2] 2 :=
  ⟨2, 1, (), ⟨⟨Both, by decide⟩, ⟨Both, by decide⟩, assignment⟩, rootMerge⟩

private def hasFirstMatch (h : History true [2] 2) : Prop :=
  let m := h.2.2.2.1
  ∃ x : ↥m.1.val, x.val.val = 0 ∧ (m.2.2 x).val.val = 0

-- C matches A versus B; the swap cannot be removed by exchanging the root's children.
example : twoTree (Equiv.refl _) ≠ twoTree (Equiv.swap first second) := by
  intro h
  have hm : hasFirstMatch (twoTree (Equiv.refl _)) := ⟨first, rfl, rfl⟩
  rw [h] at hm
  obtain ⟨x, hx, hy⟩ := hm
  have ex : x = first := Subtype.ext (Fin.ext hx)
  subst x
  change ((Equiv.swap first second first).val).val = 0 at hy
  simp [first, second] at hy

end DomainsTest.Biology.Phylogenetics.SeriallySampledRankedTrees
