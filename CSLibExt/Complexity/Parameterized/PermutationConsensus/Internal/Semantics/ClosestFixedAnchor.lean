/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSuccessors

/-! # Closest Fixed Anchor -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

-- An artificial anchor fixed by all targets need not be moved by a center:
-- cut it from the center's cycle. For each target the same swap splits a
-- nontrivial cycle of the relative permutation.
lemma remove_fixed_label {α : Type*} [Fintype α] [DecidableEq α] (A : Perm α) (z : α) :
    ∃ A' : Perm α, A' z = z ∧ moveCount A' ≤ moveCount A ∧
      ∀ B : Perm α, B z = z → moveCount (A'⁻¹*B) ≤ moveCount (A⁻¹*B) := by
  by_cases hz : A z = z
  · exact ⟨A,hz,le_rfl,fun _ _ => le_rfl⟩
  let y := A⁻¹ z
  have hy : y ≠ z := by
    intro h
    apply hz
    change A⁻¹ z = z at h
    have := congrArg A h
    simpa only [Perm.inv_def,apply_symm_apply] using this.symm
  let τ := swap z y
  let A' := A*τ
  have hA : A' z = z := by
    change A (swap z y z) = z
    rw [swap_apply_left]
    exact A.apply_symm_apply z
  have hd (B : Perm α) (hB : B z = z) : moveCount (A'⁻¹*B) ≤ moveCount (A⁻¹*B) := by
    let P := A⁻¹*B
    have hP : P z = y := congrArg (A⁻¹ : Perm α) hB
    have hsame : P.SameCycle z y := ⟨1, by rwa [zpow_one]⟩
    have ht : cycleQuotientCount (τ*P) = cycleQuotientCount P+1 :=
      cycleQuotientCount_swap_mul_of_sameCycle hy.symm hsame
    have hrel : A'⁻¹*B = τ*P := by
      simp only [A',τ,P,mul_inv_rev,swap_inv,mul_assoc]
    rw [hrel]
    change Fintype.card α - cycleQuotientCount (τ*P) ≤ Fintype.card α - cycleQuotientCount P
    rw [ht]
    omega
  have h0 := hd 1 rfl
  simp only [mul_one,moveCount_inv] at h0
  exact ⟨A',hA,h0,hd⟩

lemma anchored_viaEmbedding {n : ℕ} (p : Perm (Fin n)) :
    anchored p = p.viaEmbedding (⟨Fin.succ,Fin.succ_injective n⟩ : Fin n ↪ Fin (n+1)) := by
  let e : Fin n ↪ Fin (n+1) := ⟨Fin.succ,Fin.succ_injective n⟩
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [anchored_zero]
    exact (viaEmbedding_apply_of_notMem p e 0 (by
      rintro ⟨j,hj⟩
      have he := congrArg Fin.val hj
      change j.val+1=0 at he
      omega)).symm
  · rw [anchored_succ]
    exact (viaEmbedding_apply p e j).symm

lemma exists_anchored_of_fixed_zero {n : ℕ} (E : Perm (Fin (n+1))) (hE : E 0 = 0) :
    ∃ p : Perm (Fin n), anchored p = E := by
  have hfix (x : Fin (n+1)) : E x ≠ 0 ↔ x ≠ 0 := by
    calc
      E x ≠ 0 ↔ E x ≠ E 0 := by rw [hE]
      _ ↔ x ≠ 0 := E.injective.ne_iff
  let e := finSuccAboveEquiv (0 : Fin (n+1))
  let p : Perm (Fin n) := e.trans ((E.subtypePerm hfix).trans e.symm)
  refine ⟨p,?_⟩
  apply Equiv.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [anchored_zero,hE]
  · rw [anchored_succ]
    have hsub (s : Fin n) : (e s).val = s.succ := by
      change Fin.succAbove 0 s = s.succ
      rw [Fin.succAbove_zero]
    rw [← hsub]
    change (e (e.symm ((E.subtypePerm hfix) (e j)))).val = E j.succ
    simp only [Equiv.apply_symm_apply,subtypePerm_apply,hsub]

lemma moveCount_anchored {n : ℕ} (p : Perm (Fin n)) :
    moveCount (anchored p) = moveCount p := by rw [anchored_viaEmbedding,moveCount_viaEmbedding]

lemma moveCount_anchored_relative {n : ℕ} (p q : Perm (Fin n)) :
    moveCount ((anchored p)⁻¹*anchored q) = moveCount (p⁻¹*q) := by
  let e : Fin n ↪ Fin (n+1) := ⟨Fin.succ,Fin.succ_injective n⟩
  rw [anchored_viaEmbedding,anchored_viaEmbedding]
  change moveCount (((viaEmbeddingHom e) p)⁻¹ * (viaEmbeddingHom e) q) = _
  rw [←map_inv,←map_mul,viaEmbeddingHom_apply,moveCount_viaEmbedding]

lemma anchored_solveRelative_iff {n : ℕ} (qs : List (Perm (Fin n))) (d : ℕ) :
    solveRelative false d (qs.map anchored) = solveRelative false d qs := by
  apply Bool.eq_iff_iff.mpr
  simp only [solveRelative_correct, Bool.false_eq_true, false_implies, true_and]
  constructor
  · rintro ⟨s,h0,hall⟩
    obtain ⟨s',hfix,hbound,hD⟩ := remove_fixed_label s (0 : Fin (n+1))
    obtain ⟨u,hu⟩ := exists_anchored_of_fixed_zero s' hfix
    refine ⟨u,?_,?_⟩
    · rw [← moveCount_anchored u,hu]
      exact hbound.trans h0
    · intro q hq
      rw [← moveCount_anchored_relative u q,hu]
      exact (hD (anchored q) (anchored_zero q)).trans
        (hall _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · rintro ⟨s,h0,hall⟩
    refine ⟨anchored s,by rwa [moveCount_anchored],?_⟩
    intro u hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    rw [moveCount_anchored_relative]
    exact hall q hq

end Cslib.Complexity.PermutationConsensus.ClosestSearch
