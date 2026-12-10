/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSuccessors

/-! # Closest Block Relative -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

-- Change coordinates to the order in which the first row reads its symbols.
def referenceOrder {n : ℕ} (p : Perm (Fin n)) : Perm (Fin (n+1)) ≃* Perm (Fin (n+1)) :=
  (anchored p).symm.permCongrHom

abbrev referenceCycle (n : ℕ) : Perm (Fin (n+1)) := finRotate (n+1)

def relativeBlockTable {n : ℕ} (p q : Perm (Fin n)) : Perm (Fin (n+1)) :=
  (referenceCycle n)⁻¹ * referenceOrder p (successor q)

lemma referenceOrder_base {n : ℕ} (p : Perm (Fin n)) :
    referenceOrder p (successor p) = referenceCycle n := by
  apply Equiv.ext
  intro x
  change ((anchored p).symm.permCongr ((anchored p).permCongr (referenceCycle n))) x = _
  simp only [permCongr_apply,symm_symm,symm_apply_apply]

private lemma permCongr_isFull {X Y : Type*} (f : X ≃ Y) (Q : Perm X) (h : Q.IsCycleOn Set.univ) :
    (f.permCongr Q).IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr (f.permCongr Q).bijective, ?_⟩
  intro a _ b _
  obtain ⟨u,rfl⟩ := f.surjective a
  obtain ⟨v,rfl⟩ := f.surjective b
  obtain ⟨t,ht⟩ := h.2 (Set.mem_univ u) (Set.mem_univ v)
  refine ⟨t, ?_⟩
  change ((f.permCongrHom Q)^t) (f u) = f v
  rw [← map_zpow]
  change (f.permCongr (Q^t)) (f u) = f v
  rw [permCongr_apply,symm_apply_apply]
  exact congrArg f ht

private lemma permCongr_isFull_iff {α β : Type*} (e : α ≃ β) (P : Perm α) :
    (e.permCongr P).IsCycleOn Set.univ ↔ P.IsCycleOn Set.univ := by
  constructor
  · intro h
    have t := permCongr_isFull e.symm _ h
    have he : e.symm.permCongr (e.permCongr P) = P := by
      apply Equiv.ext
      intro x
      simp only [permCongr_apply,symm_symm,symm_apply_apply]
    rwa [he] at t
  · exact permCongr_isFull e P

lemma relativeBlockTable_isFull {n : ℕ} (p q : Perm (Fin n)) :
    (referenceCycle n * relativeBlockTable p q).IsCycleOn Set.univ := by
  rw [relativeBlockTable,mul_inv_cancel_left]
  change ((anchored p).symm.permCongr (successor q)).IsCycleOn Set.univ
  exact (permCongr_isFull_iff _ _).mpr (successor_isFull q)

lemma relativeBlockTable_exists {n : ℕ} (p : Perm (Fin n)) (s : Perm (Fin (n+1)))
    (hs : (referenceCycle n * s).IsCycleOn Set.univ) : ∃ v, relativeBlockTable p v = s := by
  let P := (referenceOrder p).symm (referenceCycle n*s)
  have hP : P.IsCycleOn Set.univ := by
    apply (permCongr_isFull_iff (anchored p).symm P).mp
    change (referenceOrder p P).IsCycleOn Set.univ
    rw [MulEquiv.apply_symm_apply]
    exact hs
  obtain ⟨v,hv⟩ := successor_of_orbit P hP
  refine ⟨v,?_⟩
  rw [relativeBlockTable,hv]
  change (referenceCycle n)⁻¹ * referenceOrder p ((referenceOrder p).symm (referenceCycle n*s)) = s
  rw [MulEquiv.apply_symm_apply,inv_mul_cancel_left]

private lemma moveCount_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : Perm α) :
    moveCount (e.permCongr P) = moveCount P := by
  have he : e.permCongr P = P.viaEmbedding e.toEmbedding := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [permCongr_apply,symm_apply_apply]
    exact (viaEmbedding_apply P e.toEmbedding y).symm
  rw [he, moveCount_viaEmbedding]

lemma relativeBlockTable_distance {n : ℕ} (p x y : Perm (Fin n)) :
    moveCount ((relativeBlockTable p x)⁻¹*relativeBlockTable p y) =
      moveCount ((successor x)⁻¹*successor y) := by
  rw [relativeBlockTable,relativeBlockTable,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,
    ← map_inv,← map_mul]
  exact moveCount_permCongr (anchored p).symm _

lemma relativeBlockTable_base {n : ℕ} (p : Perm (Fin n)) : relativeBlockTable p p = 1 := by
  rw [relativeBlockTable,referenceOrder_base,inv_mul_cancel]

lemma solveRelative_block_iff {n : ℕ} (p : Perm (Fin n)) (qs : List (Perm (Fin n))) (d : ℕ)
    (hMetric : ∀ x y : Perm (Fin n),
      within (.moves .blockInterchange) (permWord x) (permWord y) d = true ↔
        moveCount ((successor x)⁻¹*successor y) ≤ 2*d) :
    solveRelative true (2*d) (qs.map (relativeBlockTable p)) = true ↔
      ∃ v : Perm (Fin n), ∀ y ∈ p::qs,
        within (.moves .blockInterchange) (permWord v) (permWord y) d = true := by
  rw [solveRelative_correct]
  constructor
  · rintro ⟨s,h0,hshape,hall⟩
    obtain ⟨v,hv⟩ := relativeBlockTable_exists p s (hshape rfl)
    refine ⟨v, ?_⟩
    intro y hy
    apply (hMetric v y).mpr
    rw [← relativeBlockTable_distance p v y, hv]
    obtain rfl | hy := List.mem_cons.mp hy
    · simpa only [relativeBlockTable_base,mul_one,moveCount_inv] using h0
    · exact hall _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
  · rintro ⟨v,hv⟩
    refine ⟨relativeBlockTable p v, ?_, fun _ => relativeBlockTable_isFull p v, ?_⟩
    · have h := (hMetric v p).mp (hv _ List.mem_cons_self)
      rw [← relativeBlockTable_distance p v p, relativeBlockTable_base,mul_one,moveCount_inv] at h
      exact h
    · intro q hq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      rw [relativeBlockTable_distance]
      exact (hMetric v y).mp (hv y (List.mem_cons_of_mem _ hy))

end Cslib.Complexity.PermutationConsensus.ClosestSearch
