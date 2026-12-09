/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FeasibleRegisterAssignmentInstance) :
    feasibleRegisterAssignmentDec (bitEncode i) = true ↔
      WellFormed i ∧ FeasibleRegisterAssignmentFeasible i := by
  simp [feasibleRegisterAssignmentDec, bitDecode_bitEncode]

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

/-- With the labels `0, 1, 1` the operands `1` and `2` share a register, yet both must be held
while `0` is computed. -/
private theorem shared_infeasible :
    ¬ FeasibleRegisterAssignmentFeasible (fork [0, 1, 1]) := by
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

/-- The decision problem accepts the encoding of `fork [0, 0, 1]`. -/
example : feasibleRegisterAssignmentDec (bitEncode (fork [0, 0, 1])) = true := by
  simp [feasibleRegisterAssignmentDec, bitDecode_bitEncode,
    fork_wellFormed [0, 0, 1] rfl (by decide), fork_feasible]

/-- It rejects the encoding of the well-formed instance `fork [0, 1, 1]`. -/
example : WellFormed (fork [0, 1, 1]) ∧
    feasibleRegisterAssignmentDec (bitEncode (fork [0, 1, 1])) = false :=
  ⟨fork_wellFormed _ rfl (by decide), by
    simp [feasibleRegisterAssignmentDec, bitDecode_bitEncode, shared_infeasible]⟩

/-- Malformed: no label for the single vertex. Labels read as `0` past the end, and a single
held value never clashes, so the feasibility predicate alone accepts the instance. -/
example : FeasibleRegisterAssignmentFeasible (1, [], 1, []) ∧
    ¬ WellFormed ((1, [], 1, []) : FeasibleRegisterAssignmentInstance) := by
  refine ⟨⟨1, (![∅, {0}] : Fin 2 → Finset (Fin 1)), ?_⟩, fun h => absurd h.2.1 (by decide)⟩
  dsimp only [toRegisterSufficiency, RegisterSufficiency.Graph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Malformed: the label `5` is not below the register count `K = 1`. A single held value never
clashes, so the feasibility predicate alone accepts the instance. -/
example : FeasibleRegisterAssignmentFeasible (1, [], 1, [5]) ∧
    ¬ WellFormed ((1, [], 1, [5]) : FeasibleRegisterAssignmentInstance) := by
  refine ⟨⟨1, (![∅, {0}] : Fin 2 → Finset (Fin 1)), ?_⟩,
    fun h => absurd (h.2.2 5 (by simp)) (by decide)⟩
  dsimp only [toRegisterSufficiency, RegisterSufficiency.Graph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : feasibleRegisterAssignmentDec [true] = false := by
  have h : bitDecode (α := FeasibleRegisterAssignmentInstance) [true] = none := rfl
  simp [feasibleRegisterAssignmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignment
