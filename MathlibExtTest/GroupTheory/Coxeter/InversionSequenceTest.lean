/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Coxeter.InversionSequence
import MathlibExt.GroupTheory.Coxeter.Parabolic

/-! # Tests for inversion sequences and parabolic length in type A₂ -/

-- The named tests are private so their compiled proofs can be audited.
set_option linter.privateModule false

namespace CoxeterSystem

private abbrev A₂ : CoxeterMatrix (Fin 2) := CoxeterMatrix.A 2

private def cs : CoxeterSystem A₂ A₂.Group := A₂.toCoxeterSystem

private def adjacentSwap (i : Fin 2) : Equiv.Perm (Fin 3) := Equiv.swap i.castSucc i.succ

private theorem adjacentSwap_relations : A₂.IsLiftable adjacentSwap := by
  intro i j
  apply Equiv.ext
  intro x
  fin_cases i <;> fin_cases j <;> fin_cases x <;> decide

private theorem simple_zero_ne_simple_one : cs.simple 0 ≠ cs.simple 1 := by
  intro h
  have h' := congrArg (fun w ↦ cs.lift ⟨adjacentSwap, adjacentSwap_relations⟩ w (0 : Fin 3)) h
  rw [cs.lift_apply_simple, cs.lift_apply_simple] at h'
  exact (by decide : adjacentSwap 0 0 ≠ adjacentSwap 1 0) h'

private theorem length_simple_zero_mul_simple_one_pos :
    0 < cs.length (cs.simple 0 * cs.simple 1) := by
  apply Nat.pos_of_ne_zero
  intro h
  have he := congrArg (· * cs.simple 1) (cs.length_eq_zero_iff.mp h)
  exact simple_zero_ne_simple_one (by simpa [cs.simple_mul_simple_cancel_right] using he)

private theorem reduced_zero_one : cs.IsReduced [0, 1] := by
  have hpos := length_simple_zero_mul_simple_one_pos
  rcases cs.length_mul_simple (cs.simple 0) 1 with h | h
  · simpa [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.wordProd_singleton] using h
  · simp only [cs.length_simple] at h
    omega

-- Both implications can be used on the two-letter reduced word.
private theorem leftInvSeq_zero_one : (cs.leftInvSeq [0, 1]).Nodup ∧ cs.IsReduced [0, 1] := by
  have h := (cs.isReduced_iff_nodup_leftInvSeq [0, 1]).mp reduced_zero_one
  exact ⟨h, (cs.isReduced_iff_nodup_leftInvSeq [0, 1]).mpr h⟩

private theorem rightInvSeq_zero_one : (cs.rightInvSeq [0, 1]).Nodup ∧ cs.IsReduced [0, 1] := by
  have h := (cs.isReduced_iff_nodup_rightInvSeq [0, 1]).mp reduced_zero_one
  exact ⟨h, (cs.isReduced_iff_nodup_rightInvSeq [0, 1]).mpr h⟩

private theorem invSeq_nil : (cs.leftInvSeq []).Nodup ∧ (cs.rightInvSeq []).Nodup := by
  have hr : cs.IsReduced [] := by simp [CoxeterSystem.IsReduced]
  exact ⟨(cs.isReduced_iff_nodup_leftInvSeq []).mp hr,
    (cs.isReduced_iff_nodup_rightInvSeq []).mp hr⟩

-- Repeating a simple generator creates a duplicate in both sequences.
private theorem repeated_letter : ¬cs.IsReduced [0, 0] ∧ ¬(cs.leftInvSeq [0, 0]).Nodup ∧
    ¬(cs.rightInvSeq [0, 0]).Nodup := by
  have h : ¬cs.IsReduced [0, 0] := by
    simp [CoxeterSystem.IsReduced, cs.wordProd_cons]
  exact ⟨h, fun hn ↦ h ((cs.isReduced_iff_nodup_leftInvSeq _).mpr hn),
    fun hn ↦ h ((cs.isReduced_iff_nodup_rightInvSeq _).mpr hn)⟩

private abbrev D : Set (Fin 2) := {1}

private theorem simple_one_mem : cs.simple 1 ∈ Subgroup.closure (cs.simple '' D) :=
  Subgroup.subset_closure ⟨1, rfl, rfl⟩

private theorem eq_one_or_simple_one {u : A₂.Group}
    (hu : u ∈ Subgroup.closure (cs.simple '' D)) : u = 1 ∨ u = cs.simple 1 := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    exact Or.inr (congrArg cs.simple (Set.mem_singleton_iff.mp hi))
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [cs.simple_mul_simple_self]
  | inv x _ hx => rcases hx with rfl | rfl <;> simp

private theorem simple_zero_minimal (u : A₂.Group)
    (hu : u ∈ Subgroup.closure (cs.simple '' D)) :
    cs.length (cs.simple 0) ≤ cs.length (cs.simple 0 * u) := by
  rcases eq_one_or_simple_one hu with rfl | rfl
  · simp
  · rw [cs.length_simple]
    exact length_simple_zero_mul_simple_one_pos

private theorem length_add_of_minimal : cs.length (cs.simple 0 * cs.simple 1) = cs.length (cs.simple 0) +
    cs.length (cs.simple 1) :=
  cs.parabolic_length_add D _ simple_zero_minimal _ simple_one_mem

private theorem reduced_append_of_minimal : cs.IsReduced ([0] ++ [1]) := by
  apply cs.isReduced_append_of_parabolic_minimal D
  · simp [CoxeterSystem.IsReduced]
  · simp [CoxeterSystem.IsReduced]
  · simp
  · simpa using simple_zero_minimal

-- The same subgroup contains a shorter representative for the coset of s₁.
private theorem simple_one_not_minimal : ¬(∀ u ∈ Subgroup.closure (cs.simple '' D),
    cs.length (cs.simple 1) ≤ cs.length (cs.simple 1 * u)) := by
  intro h
  simpa using h _ simple_one_mem

private theorem length_add_fails_of_not_minimal : cs.length (cs.simple 1 * cs.simple 1) ≠ cs.length (cs.simple 1) +
    cs.length (cs.simple 1) := by
  simp

-- Membership of the appended generators is necessary even for a minimal prefix.
private theorem reduced_append_fails_without_membership : (0 : Fin 2) ∉ D ∧ ¬cs.IsReduced ([0] ++ [0]) := by
  simp [CoxeterSystem.IsReduced, cs.wordProd_cons]

end CoxeterSystem
