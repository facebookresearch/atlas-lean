/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestDummy
public import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! # Closest Pattern -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm Function

variable {α β : Type*} [DecidableEq α]

abbrev swapImage (e : β ↪ α) (i : β) (z : α) : β ↪ α :=
  e.trans (swap (e i) z).toEmbedding

lemma swapImage_self (e : β ↪ α) (i : β) (z : α) : swapImage e i z i = z :=
  swap_apply_left _ _

lemma swapImage_other (e : β ↪ α) (i j : β) (z : α)
    (hji : j ≠ i) (hz : z ∉ Set.range e) : swapImage e i z j = e j := by
  exact swap_apply_of_ne_of_ne (fun h => hji (e.injective h)) (fun h => hz ⟨j,h⟩)

-- Realization of a fixed permutation pattern respects replacement of one
-- slot label by a previously unused label.
lemma viaEmbedding_swapImage (p : Perm β) (e : β ↪ α) (i : β) (z : α) :
    p.viaEmbedding (swapImage e i z) = swap (e i) z * p.viaEmbedding e * swap (e i) z := by
  let s := swap (e i) z
  change p.viaEmbedding (e.trans s.toEmbedding) = s * p.viaEmbedding e * s
  ext x
  simp only [mul_apply]
  by_cases hx : x ∈ Set.range (e.trans s.toEmbedding)
  · obtain ⟨y,rfl⟩ := hx
    rw [viaEmbedding_apply]
    change s (e (p y)) = s (p.viaEmbedding e (s (s (e y))))
    rw [swap_apply_self, viaEmbedding_apply]
  · have hno : s x ∉ Set.range e := by
      rintro ⟨y,hy⟩
      apply hx
      refine ⟨y,?_⟩
      change s (e y) = x
      rw [hy, swap_apply_self]
    rw [viaEmbedding_apply_of_notMem _ _ _ hx, viaEmbedding_apply_of_notMem _ _ _ hno]
    exact (swap_apply_self _ _ _).symm

variable [Fintype α]

lemma pattern_distance_replace (p : Perm β) (e : β ↪ α) (i : β) (z : α) (B : Perm α)
    (hz : z ∉ Set.range e) (hy : B (e i) = e i) :
    moveCount ((p.viaEmbedding (swapImage e i z))⁻¹ * B) ≤
      moveCount ((p.viaEmbedding e)⁻¹ * B) := by
  rw [viaEmbedding_swapImage]
  exact moveCount_replace_dummy _ _ (fun h => hz ⟨i,h⟩) hy
    (viaEmbedding_apply_of_notMem _ _ _ hz)

lemma pattern_distance_replace_eq (p : Perm β) (e : β ↪ α) (i : β) (z : α) (B : Perm α)
    (hz : z ∉ Set.range e) (hy : B (e i) = e i) (hz' : B z = z) :
    moveCount ((p.viaEmbedding (swapImage e i z))⁻¹ * B) =
      moveCount ((p.viaEmbedding e)⁻¹ * B) := by
  rw [viaEmbedding_swapImage]
  exact moveCount_replace_dummy_eq _ _ (fun h => hz ⟨i,h⟩) hy
    (viaEmbedding_apply_of_notMem _ _ _ hz) hz'

end Cslib.Complexity.PermutationConsensus.ClosestSearch
