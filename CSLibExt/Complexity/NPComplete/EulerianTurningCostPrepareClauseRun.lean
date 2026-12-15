/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseFinishRun

/-!
# Running the short-clause preparation machine

The input word is an encoded clause of width at most three. Reading and comparing it chooses
one finite template. The compiled emitter writes all prepared clauses with the canonical
nested framing, then restores the work stacks. The bit bound includes the shifted name words,
all frames, and the final output reversal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

private theorem templateNameBits (names : Fin 3 → ℕ) (B : ℕ) (hbase : 2 ≤ B)
    (hn : ∀ i, (encodeNat (names i + 3)).length ≤ B) (lit : ℕ × Bool) (hl : lit.1 < 6) :
    (encodeNat (instantiateTemplate names lit).1).length ≤ B := by
  unfold instantiateTemplate
  split
  · rename_i h
    exact hn ⟨lit.1 - 3, h.1⟩
  · rename_i h
    have hh : lit.1 = 0 ∨ lit.1 = 1 ∨ lit.1 = 2 := by omega
    have h0 : (encodeNat lit.1).length ≤ 2 := by rcases hh with ht | ht | ht <;> rw [ht] <;> decide
    exact h0.trans hbase

private theorem encodedList_length_bound {A : Type} [BitstringEncoding A]
    (xs : List A) (B : ℕ) (h : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem bitEncodeTemplateRow_bound (names : Fin 3 → ℕ) (B : ℕ) (hbase : 2 ≤ B)
    (hn : ∀ i, (encodeNat (names i + 3)).length ≤ B) (row : List (ℕ × Bool))
    (hs : ∀ lit ∈ row, lit.1 < 6) (hw : row.length ≤ 3) :
    (bitEncode (row.map (instantiateTemplate names))).length ≤ 3 * (4 * B + 5) := by
  have h := encodedList_length_bound (row.map (instantiateTemplate names)) (2 * B + 2) (by
    intro x hx
    obtain ⟨lit, hl, rfl⟩ := List.mem_map.mp hx
    rcases hpair : instantiateTemplate names lit with ⟨a, b⟩
    have he := templateNameBits names B hbase hn lit (hs lit hl)
    rw [hpair] at he
    change (encodeNat a).length ≤ B at he
    change (delimit (encodeNat a) ++ [b]).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega)
  rw [List.length_map, show 2 * (2 * B + 2) + 1 = 4 * B + 5 by omega] at h
  exact h.trans (Nat.mul_le_mul_right (4 * B + 5) hw)

/-- The padding and canonical framing increase the size of a short clause by at most a linear
factor in its encoded input length. -/
theorem preparedClauseWord_length_le (cs : List (ℕ × Bool)) (hw : cs.length ≤ 3) :
    (bitEncode (prepareClause cs)).length ≤ 200 * (bitEncode cs).length + 1000 := by
  let names := clauseNames cs
  let slots := slotsOfSigns (clauseSigns cs)
  let eqName (i j : Fin 3) := decide (names i = names j)
  let rows := clauseTemplate eqName slots
  let B := (bitEncode cs).length + 3
  let R := 3 * (4 * B + 5)
  have hSlots : slots.map (fun s => (names s.1, s.2)) = cs := read_slots_input_reconstruct cs hw
  have hSlotsLen : slots.length ≤ 3 := by
    have h := congrArg List.length hSlots
    rw [List.length_map] at h
    rwa [h]
  obtain ⟨hCount, hShape⟩ := clauseTemplate_bounds eqName slots names (fun _ _ => rfl) hSlotsLen
  have hEq : rows.map (List.map (instantiateTemplate names)) = prepareClause cs := by
    exact (instantiate_clauseTemplate eqName names (fun _ _ => rfl) slots).trans
      (congrArg prepareClause hSlots)
  have hlen := encodedList_length_bound (rows.map (List.map (instantiateTemplate names))) R (by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact bitEncodeTemplateRow_bound names B (by dsimp [B]; omega)
      (loadedName_length_le cs) c (hShape c hc).2 (hShape c hc).1.le)
  rw [List.length_map, hEq] at hlen
  have hcount := Nat.mul_le_mul_right (2 * R + 1) hCount
  have hsum : (bitEncode (prepareClause cs)).length ≤ 8 * (2 * R + 1) := hlen.trans hcount
  dsimp only [R, B] at hsum
  omega

/-- Comparing and rendering the loaded names writes the exact prepared word in reverse.
Every other stack remains as it was at the beginning of this stage. -/
theorem renderClause_run (l : Fin 12 ↪ K) (S U : Store K) (cs : List (ℕ × Bool))
    (hw : cs.length ≤ 3) (hs : S (l 0) = bitEncode cs) (hU : ClauseLoaded l cs S U) :
    Works (renderClause l (clauseSigns cs)) (600 * ((S (l 0)).length + 1) + 2000) U
      (some ((), update U (l 11) (bitEncode (prepareClause cs)).reverse)) := by
  let compare := shiftedLayout l 3 5 (by decide)
  let printer := shiftedLayout l 3 9 (by decide)
  let signs := clauseSigns cs
  let names := clauseNames cs
  let B := (S (l 0)).length + 3
  let R := 3 * (4 * B + 5)
  have hWord (i : Fin 3) : (encodeNat (names i + 3)).length ≤ B := by
    dsimp only [B]
    rw [hs]
    exact loadedName_length_le cs i
  let table := (decide (names 0 = names 1), decide (names 0 = names 2), decide (names 1 = names 2))
  have hCmp : Works (compareThreeNames compare) (9 * B + 10) U (some (table, U)) := by
    apply compareThreeNames_run compare U B names (hU.high 6 (by decide)) (hU.high 7 (by decide))
    · exact hU.names
    · intro i
      change (U (clauseRegister l i)).length ≤ B
      rw [hU.names i]
      exact hWord i
  let slots := slotsOfSigns signs
  let rows := clauseTemplate (nameEqualityTable table) slots
  have hslot : slots.map (fun s => (names s.1, s.2)) = cs := read_slots_input_reconstruct cs hw
  have hsCount : slots.length ≤ 3 := by
    have hh := congrArg List.length hslot
    rw [List.length_map] at hh
    rwa [hh]
  have hEq := nameEqualityTable_correct names
  obtain ⟨hCount, hShape⟩ := clauseTemplate_bounds (nameEqualityTable table) slots names hEq hsCount
  have hExact : rows.map (List.map (instantiateTemplate names)) = prepareClause cs :=
    (instantiate_clauseTemplate (nameEqualityTable table) names hEq slots).trans
      (congrArg prepareClause hslot)
  have hBoundR (r : List (ℕ × Bool)) (hr : r ∈ rows) :
      (bitEncode (r.map (instantiateTemplate names))).length ≤ R :=
    bitEncodeTemplateRow_bound names B (by dsimp [B]; omega) hWord r
      (hShape r hr).2 (hShape r hr).1.le
  have hReady : TemplateReady printer names B U :=
    ⟨hU.names, fun i => by
        change (U (clauseRegister l i)).length ≤ B
        rw [hU.names i]
        exact hWord i,
      hU.high 6 (by decide), hU.high 7 (by decide), hU.high 8 (by decide),
      hU.high 9 (by decide), hU.high 10 (by decide)⟩
  have hEmit : Works (emitTemplateFormula printer rows)
      ((rows.length + 1) * ((3 + 1) * (8 * B + 13) + 2 * (R + 1))) U
      (some ((), update U (l 11) (bitEncode (prepareClause cs)).reverse)) := by
    have h := emitTemplateFormula_run printer U B 3 R names rows (by dsimp [B]; omega)
      (fun r hr => (hShape r hr).2) (fun r hr => (hShape r hr).1.le) hBoundR hReady
    rw [hExact, show printer 8 = l 11 from rfl, hU.high 11 (by decide), List.append_nil] at h
    exact h
  have hBoth := bind_some (q := fun t => emitTemplateFormula printer
    (clauseTemplate (nameEqualityTable t) slots)) hCmp hEmit
  refine hBoth.mono ?_
  change rows.length ≤ 8 at hCount
  let E := (3 + 1) * (8 * B + 13) + 2 * (R + 1)
  have hm : (rows.length + 1) * E ≤ 9 * E :=
    Nat.mul_le_mul_right E (Nat.add_le_add_right hCount 1)
  exact (Nat.add_le_add_left hm (9 * B + 10)).trans (by dsimp only [E, B, R]; omega)

/-- The whole clause program leaves precisely the canonical prepared encoding in the original
clause field. Its actual running-time bound is linear in the original field's bit length. -/
theorem prepareClauseProgram_run (l : Fin 12 ↪ K) (S : Store K) (cs : List (ℕ × Bool))
    (hw : cs.length ≤ 3) (hs : S (l 0) = bitEncode cs)
    (hempty : ∀ i : Fin 12, i ≠ 0 → S (l i) = []) :
    Works (prepareClauseProgram l) (1000 * ((S (l 0)).length + 1) + 5000) S
      (some ((), update S (l 0) (bitEncode (prepareClause cs)))) := by
  obtain ⟨U, hInit, hU⟩ := readAndFillClause_run l S cs hw hs hempty
  have hr := renderClause_run l S U cs hw hs hU
  have hFin := finishClause_run l cs S U hU hempty ((S (l 0)).length + 3) (fun i => by
    rw [hU.names i, hs]
    exact loadedName_length_le cs i) (bitEncode (prepareClause cs))
  have hTail := bind_some (q := fun _ => finishClause l) hr hFin
  have h := bind_some (q := fun signs => bind (renderClause l signs) (fun _ => finishClause l))
    hInit hTail
  refine h.mono ?_
  have hsize := preparedClauseWord_length_le cs hw
  rw [← hs] at hsize
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
