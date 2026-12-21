/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.OLAMeasureBound

/-! # Checks for the OLA measure bound -/

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open WantedExt.Biology.OLAMeasureBoundWanted

private def balanced : PlaneTree (Fin 4) :=
  .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))

private def moved : PlaneTree (Fin 4) :=
  .node (.leaf 1) (.node (.node (.leaf 0) (.leaf 2)) (.leaf 3))

private def swapped : PlaneTree (Fin 4) :=
  .node (.node (.leaf 3) (.leaf 2)) (.node (.leaf 1) (.leaf 0))

private theorem balanced_leaves : balanced.leaves = (Finset.univ : Finset (Fin 4)).val := by
  decide

private theorem moved_leaves : moved.leaves = (Finset.univ : Finset (Fin 4)).val := by
  decide

private theorem swapped_leaves : swapped.leaves = (Finset.univ : Finset (Fin 4)).val := by
  decide

private theorem one_move : IsRSPRStep balanced moved := by
  refine ⟨balanced_leaves, moved_leaves, {0}, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem distance_one : rsprDist balanced moved = 1 := by
  have hreach : RSPRReachIn 1 balanced moved := by
    refine ⟨Fin.cases balanced (fun _ => moved), rfl, rfl, ?_⟩
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact one_move
  have hle : rsprDist balanced moved ≤ 1 := Nat.sInf_le hreach
  have hmin : RSPRReachIn (rsprDist balanced moved) balanced moved :=
    Nat.sInf_mem (s := {k | RSPRReachIn k balanced moved}) ⟨1, hreach⟩
  have hne : rsprDist balanced moved ≠ 0 := by
    intro h
    rw [h] at hmin
    obtain ⟨f, h₀, hlast, _⟩ := hmin
    have he : f (Fin.last 0) = balanced := h₀
    exact (by decide : clusters balanced ≠ clusters moved) (he ▸ hlast)
  omega

example :
    (∃ σ : Equiv.Perm (Fin 4), olaDist σ balanced moved ≤ 28) ∧
      olaMeasure balanced moved ≤ 28 := by
  simpa only [distance_one, Nat.mul_one] using
    olaMeasure_bounded_by_rsprDist balanced moved balanced_leaves moved_leaves

example :
    (∃ σ : Equiv.Perm (Fin 4), olaDist σ balanced swapped = 0) ∧
      olaMeasure balanced swapped = 0 := by
  have hreach : RSPRReachIn 0 balanced swapped :=
    ⟨fun _ => balanced, rfl, by decide, Fin.elim0⟩
  have hd : rsprDist balanced swapped = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hreach)
  obtain ⟨⟨σ, hσ⟩, hm⟩ :=
    olaMeasure_bounded_by_rsprDist balanced swapped balanced_leaves swapped_leaves
  rw [hd, Nat.mul_zero] at hσ hm
  exact ⟨⟨σ, Nat.eq_zero_of_le_zero hσ⟩, Nat.eq_zero_of_le_zero hm⟩
