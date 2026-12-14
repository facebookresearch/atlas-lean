/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.LongestSubsequenceMandatoryMatchLayers
public meta import MathlibExt.Combinatorics.Words.LongestSubsequenceMandatoryMatchLayers

import Mathlib.Tactic

open MatchLayer
private def x : Fin 2 → Bool := fun _ => true
private def y : Fin 3 → Bool := fun _ => true
example : Align x y {(0,0),(1,2)} := by simp [Align,Before,x,y]
example : ¬Align x y {(0,1),(1,0)} := by simp [Align,Before,x,y]

private def u (i : Fin 2) := i.val==0
private def v (i : Fin 3) := i.val==0
example : Align u v {(0,0),(1,1)} ∧ Align u v {(0,0),(1,2)} := by simp [Align,Before,u,v]
example (S : Finset (Fin 2 × Fin 3)) (h : Align u v S) (size : S.card=2) : (0,0) ∈ S := by
  have inj : Set.InjOn (fun p : Fin 2 × Fin 3 => p.1) (S : Set (Fin 2 × Fin 3)) := by
    intro p pm q qm e; by_contra ne
    rcases h.2 _ pm _ qm ne with lt|lt
    · exact lt.1.ne e
    · exact lt.1.ne e.symm
  have eq : S.image Prod.fst=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_image_of_injOn inj,size]; decide)
  have seen : 0 ∈ S.image Prod.fst := eq ▸ Finset.mem_univ _
  obtain ⟨⟨i,j⟩,m,rfl'⟩ := Finset.mem_image.mp seen; change i=0 at rfl'; subst i
  have match' := h.1 _ m; change true=(j.val==0) at match'
  have e : j=0 := Fin.ext (beq_iff_eq.mp match'.symm); simpa [e] using m
