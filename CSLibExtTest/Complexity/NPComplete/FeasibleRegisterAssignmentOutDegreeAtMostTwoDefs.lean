/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance) :
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible i := by
  simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode]

/-- Arcs that all go from a smaller to a larger vertex form no cycle. -/
private theorem acyclic_of_increasing {n : ℕ} (A : List (ℕ × ℕ)) (h : ∀ a ∈ A, a.1 < a.2)
    (v : Fin n) : ¬ Relation.TransGen (fun u w : Fin n => ((u : ℕ), (w : ℕ)) ∈ A) v v := by
  intro hc
  have key : ∀ a b : Fin n, Relation.TransGen (fun u w : Fin n => ((u : ℕ), (w : ℕ)) ∈ A) a b →
      (a : ℕ) < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- The vertex `0` with the operands `1` and `2`, two registers, and the register labels
`regs`. -/
private abbrev fork (regs : List ℕ) :
    FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance :=
  (3, [(0, 1), (0, 2)], 2, regs)

/-- With the labels `0, 0, 1` the order `1, 2, 0` works: the operands `1` and `2` sit in
different registers while `0` is computed. -/
private theorem fork_feasible :
    FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible (fork [0, 0, 1]) := by
  refine ⟨(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)),
    (![∅, {1}, {1, 2}, {0}] : Fin 4 → Finset (Fin 3)), ?_⟩
  dsimp only [FeasibleRegisterAssignment.toRegisterSufficiency, RegisterSufficiency.Graph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The digraph and register count of `fork` form a well-formed REGISTER SUFFICIENCY instance. -/
private theorem base_wellFormed : RegisterSufficiency.WellFormed (3, [(0, 1), (0, 2)], 2) :=
  ⟨by decide, by decide, acyclic_of_increasing (n := 3) _ (by decide), by decide⟩

/-- `fork regs` is well formed when `regs` has three labels below `2`. -/
private theorem fork_wellFormed (regs : List ℕ) (hl : regs.length = 3) (hr : ∀ r ∈ regs, r < 2) :
    FeasibleRegisterAssignment.WellFormed (fork regs) :=
  ⟨base_wellFormed, hl, hr⟩

/-- The vertex `0` with the operands `1`, `2` and `3`, three registers, and the labels
`0, 0, 1, 2`. -/
private abbrev star : FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance :=
  (4, [(0, 1), (0, 2), (0, 3)], 3, [0, 0, 1, 2])

/-- `fork [0, 0, 1]` is well formed here: `0` has out-degree `2` and the leaves `0`. -/
private theorem fork_wellFormed' : WellFormed (fork [0, 0, 1]) := by
  refine ⟨fork_wellFormed _ rfl (by decide), fun v => ?_⟩
  refine (Set.ncard_le_ncard (t := (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) ?_).trans ?_
  · intro u hu
    change ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 2)] at hu
    revert hu
    revert u v
    decide
  · rw [Set.ncard_coe_finset]
    decide

/-- The decision problem accepts the encoding of `fork [0, 0, 1]`. -/
example : feasibleRegisterAssignmentOutDegreeAtMostTwoDec (bitEncode (fork [0, 0, 1])) = true := by
  simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode, fork_wellFormed',
    fork_feasible]

/-- The restriction: `star` is a well-formed and feasible FEASIBLE REGISTER ASSIGNMENT instance,
but `0` has three operands, so this problem rejects it. -/
example : FeasibleRegisterAssignment.WellFormed star ∧
    FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible star ∧
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec (bitEncode star) = false := by
  have hw : ¬ WellFormed star := by
    rintro ⟨-, h⟩
    have h0 := h (0 : Fin 4)
    have hsub : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊆
        {u | (RegisterSufficiency.Graph
          (FeasibleRegisterAssignment.toRegisterSufficiency star)).Adj (0 : Fin 4) u} := by
      intro u hu
      rw [Finset.mem_coe] at hu
      show (((0 : Fin 4) : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 2), (0, 3)]
      revert hu
      revert u
      decide
    have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h3
    exact absurd (h3.trans h0) (by decide)
  refine ⟨⟨⟨by decide, by decide, acyclic_of_increasing (n := 4) _ (by decide), by decide⟩, rfl,
    by decide⟩, ?_, ?_⟩
  · refine ⟨(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)),
      (![∅, {1}, {1, 2}, {1, 2, 3}, {0}] : Fin 5 → Finset (Fin 4)), ?_⟩
    dsimp only [FeasibleRegisterAssignment.toRegisterSufficiency, RegisterSufficiency.Graph]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode, hw]

/-- It rejects the encoding of the well-formed instance `fork [0, 1, 1]`, whose operands share a
register. -/
example : WellFormed (fork [0, 1, 1]) ∧
    feasibleRegisterAssignmentOutDegreeAtMostTwoDec (bitEncode (fork [0, 1, 1])) = false := by
  have hinf : ¬ FeasibleRegisterAssignment.FeasibleRegisterAssignmentFeasible (fork [0, 1, 1]) := by
    rintro ⟨v, S, -, hS0, -, hstep, hreg⟩
    obtain ⟨k, hk⟩ : ∃ k, v k = (0 : Fin 3) := ⟨v.symm (0 : Fin 3), by simp⟩
    have h1 : (1 : Fin 3) ∈ S k.castSucc := (hstep k).2.2 (1 : Fin 3)
      (by show ((v k : ℕ), (1 : ℕ)) ∈ [(0, 1), (0, 2)]; rw [hk]; decide)
    have h2 : (2 : Fin 3) ∈ S k.castSucc := (hstep k).2.2 (2 : Fin 3)
      (by show ((v k : ℕ), (2 : ℕ)) ∈ [(0, 1), (0, 2)]; rw [hk]; decide)
    have hpos : 0 < (k.castSucc : ℕ) := by
      rcases Nat.eq_zero_or_pos (k.castSucc : ℕ) with h | h
      · rw [show k.castSucc = 0 from Fin.ext h, hS0] at h1
        simp at h1
      · exact h
    exact absurd (hreg _ hpos (1 : Fin 3) h1 (2 : Fin 3) h2 rfl) (by decide)
  refine ⟨⟨fork_wellFormed _ rfl (by decide), fun v => ?_⟩, ?_⟩
  · refine (Set.ncard_le_ncard (t := (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) ?_).trans ?_
    · intro u hu
      change ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (0, 2)] at hu
      revert hu
      revert u v
      decide
    · rw [Set.ncard_coe_finset]
      decide
  · simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, bitDecode_bitEncode, hinf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : feasibleRegisterAssignmentOutDegreeAtMostTwoDec [true] = false := by
  have h : bitDecode (α := FeasibleRegisterAssignment.FeasibleRegisterAssignmentInstance) [true] =
      none := rfl
  simp [feasibleRegisterAssignmentOutDegreeAtMostTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
