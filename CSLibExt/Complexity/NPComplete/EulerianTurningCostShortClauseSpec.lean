/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostShortClauseRun
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseTemplate

/-!
# From a short clause to the finite template inputs

The three optional signs identify the present positions in their original order. The absent
positions have logical default name zero. The reader leaves those name stacks empty; the caller
can write the fixed shifted default there before running the equality comparisons.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The three name values associated with an input clause. The default for an absent slot is 0. -/
def clauseNames (cs : List (ℕ × Bool)) (i : Fin 3) : ℕ := (cs[i.val]?.map Prod.fst).getD 0

/-- The optional signs in the input clause's three slots. -/
def clauseSigns (cs : List (ℕ × Bool)) (i : Fin 3) : Option Bool := cs[i.val]?.map Prod.snd

/-- The present slots, in original clause order, with their recorded signs. -/
def slotsOfSigns (signs : Fin 3 → Option Bool) : List LiteralSlot :=
  (List.finRange 3).filterMap fun i => (signs i).map (i, ·)

private theorem finRange_three : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide

omit [DecidableEq K] in
private theorem slot_value_eq_iff {i j : Fin 3} (l : Fin 6 ↪ K) :
    nameLocation l i = nameLocation l j ↔ i = j := by
  constructor
  · intro h
    have he := congrArg Fin.val (l.injective h)
    change 3 + i.val = 3 + j.val at he
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

omit [DecidableEq K] in
private theorem nameLocation_not_small (l : Fin 6 ↪ K) (i : Fin 3) (j : Fin 6) (hj : j.val < 3) :
    nameLocation l i ≠ l j := by
  intro h
  have he := congrArg Fin.val (l.injective h)
  change 3 + i.val = j.val at he
  omega

/-- The slots computed from the actual signs decode back to the exact original clause. -/
theorem read_slots_input_reconstruct (cs : List (ℕ × Bool)) (h : cs.length ≤ 3) :
    (slotsOfSigns (clauseSigns cs)).map (fun s => (clauseNames cs s.1, s.2)) = cs := by
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · have he : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at h
      omega)
    subst rest
    rfl

/-- A bound on the raw bit word of any name actually read from a clause. -/
theorem clauseNameWord_length_le (cs : List (ℕ × Bool)) (i : Fin 3) :
    (encodeNat (clauseNames cs i)).length ≤ (bitEncode cs).length := by
  cases he : cs[i.val]? with
  | none =>
    simp only [clauseNames, he, Option.map_none, Option.getD_none]
    change 0 ≤ _
    exact Nat.zero_le _
  | some a =>
    obtain ⟨a, b⟩ := a
    have member (ls : List (ℕ × Bool)) (j : ℕ) (h : ls[j]? = some (a, b)) : (a, b) ∈ ls := by
      induction ls generalizing j with
      | nil => simp at h
      | cons t ls ih =>
        cases j with
        | zero => exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
        | succ j => exact List.mem_cons_of_mem _ (ih j h)
    have hm := member cs i.val he
    have aux (ls : List (ℕ × Bool)) (ha : (a, b) ∈ ls) :
        (encodeNat a).length ≤ (bitEncode ls).length := by
      induction ls with
      | nil => exact (List.not_mem_nil ha).elim
      | cons t ls ih =>
        change _ ≤ (delimit (bitEncode t) ++ bitEncode ls).length
        rw [List.length_append]
        rcases List.mem_cons.mp ha with rfl | hr
        · change _ ≤ (delimit (delimit (encodeNat a) ++ [b])).length + _
          simp only [length_delimit, List.length_append, List.length_cons, List.length_nil]
          omega
        · have h := ih hr
          omega
    simpa only [clauseNames, he, Option.map_some, Option.getD_some] using aux cs hm

/-- The specified result of reading a short clause. -/
def shortClauseResult (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K) :
    (Fin 3 → Option Bool) × Store K := readSlotsResult l (List.finRange 3) cs (fun _ => none) S

/-- The actual short-clause code runs against its exact functional result. Its time is linear
in encoded clause length and does not depend on the numeric sizes of variable names. -/
theorem readShortClause_run (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    (hw : cs.length ≤ 3) (h₀ : S (l 0) = bitEncode cs) (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (hfresh : ∀ i, S (nameLocation l i) = []) :
    Works (readShortClause l) (4 * (8 * (S (l 0)).length + 21)) S
      (some (shortClauseResult l cs S)) := by
  have hlen : cs.length ≤ (List.finRange 3).length := by simpa using hw
  have hr := readSlots_run l (List.finRange 3) cs (fun _ => none) S (S (l 0)).length hlen
    (List.nodup_finRange 3) h₀ le_rfl h₁ h₂ (fun i _ => hfresh i)
  simpa only [readShortClause, shortClauseResult, List.length_finRange] using hr

/-- The signs in the functional reading result are exactly those obtained by indexing the
input clause. -/
theorem shortClauseResult_signs (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    (hw : cs.length ≤ 3) : (shortClauseResult l cs S).1 = clauseSigns cs := by
  funext i
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · have he : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at hw
      omega)
    subst rest
    fin_cases i <;> rfl

/-- The reader consumes the clause field and restores both scratch stacks. -/
theorem shortClauseResult_scratch (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    (hw : cs.length ≤ 3) (h₀ : S (l 0) = bitEncode cs) (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) :
    let T := (shortClauseResult l cs S).2
    T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] := by
  have ne (i : Fin 3) (j : Fin 6) (hj : j.val < 3) : l j ≠ nameLocation l i :=
    (nameLocation_not_small l i j hj).symm
  have bitnil : bitEncode ([] : List (ℕ × Bool)) = [] := rfl
  have h10 : l 1 ≠ l 0 := fun h => (by decide : (1 : Fin 6) ≠ 0) (l.injective h)
  have h20 : l 2 ≠ l 0 := fun h => (by decide : (2 : Fin 6) ≠ 0) (l.injective h)
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ⟨h₀, h₁, h₂⟩
  · rcases a with ⟨n, s⟩
    simp [shortClauseResult, finRange_three, readSlotsResult, setTwo, bitnil, h₁, h₂, h10, h20,
      ne 0 0 (by decide), ne 0 1 (by decide), ne 0 2 (by decide)]
  · rcases a with ⟨n, s⟩
    rcases b with ⟨m, t⟩
    simp [shortClauseResult, finRange_three, readSlotsResult, setTwo, bitnil, h₁, h₂, h10, h20,
      ne 0 1 (by decide), ne 0 2 (by decide), ne 1 0 (by decide), ne 1 1 (by decide),
      ne 1 2 (by decide)]
  · have he : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at hw
      omega)
    subst rest
    rcases a with ⟨n, s⟩
    rcases b with ⟨m, t⟩
    rcases c with ⟨k, u⟩
    simp [shortClauseResult, finRange_three, readSlotsResult, setTwo, bitnil, h₁, h₂, h10, h20,
      ne 0 1 (by decide), ne 0 2 (by decide), ne 1 1 (by decide), ne 1 2 (by decide),
      ne 2 0 (by decide), ne 2 1 (by decide), ne 2 2 (by decide)]

/-- A present literal leaves its shifted canonical name; an absent slot stays unchanged. -/
theorem shortClauseResult_name (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    (hw : cs.length ≤ 3) (i : Fin 3) :
    (shortClauseResult l cs S).2 (nameLocation l i) =
      if (clauseSigns cs i).isSome then encodeNat (clauseNames cs i + 3)
      else S (nameLocation l i) := by
  have ne (j : Fin 3) : nameLocation l j ≠ l 0 := nameLocation_not_small l j 0 (by decide)
  have dif {a b : Fin 3} (h : a ≠ b) : nameLocation l a ≠ nameLocation l b :=
    fun he => h ((slot_value_eq_iff l).mp he)
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rcases a with ⟨n, s⟩
    fin_cases i <;> simp [shortClauseResult, finRange_three, readSlotsResult, setTwo,
      clauseSigns, clauseNames, ne, slot_value_eq_iff]
  · rcases a with ⟨n, s⟩
    rcases b with ⟨m, t⟩
    fin_cases i <;> simp [shortClauseResult, finRange_three, readSlotsResult, setTwo,
      clauseSigns, clauseNames, ne, slot_value_eq_iff,
      dif (show (0 : Fin 3) ≠ 1 by decide)]
  · have he : rest = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at hw
      omega)
    subst rest
    rcases a with ⟨n, s⟩
    rcases b with ⟨m, t⟩
    rcases c with ⟨k, u⟩
    fin_cases i <;> simp [shortClauseResult, finRange_three, readSlotsResult, setTwo,
      clauseSigns, clauseNames, ne,
      dif (show (0 : Fin 3) ≠ 1 by decide), dif (show (0 : Fin 3) ≠ 2 by decide),
      dif (show (1 : Fin 3) ≠ 2 by decide)]

/-- Reading a bounded clause does not change a stack outside the reader's layout. -/
theorem shortClauseResult_frame (l : Fin 6 ↪ K) (cs : List (ℕ × Bool)) (S : Store K)
    {k : K} (hk : k ∉ Set.range l) : (shortClauseResult l cs S).2 k = S k := by
  have h (slots : List (Fin 3)) (cs : List (ℕ × Bool)) (signs : Fin 3 → Option Bool)
      (S : Store K) : (readSlotsResult l slots cs signs S).2 k = S k := by
    induction slots generalizing cs signs S with
    | nil => rfl
    | cons i slots ih =>
      rcases cs with _ | ⟨⟨n, b⟩, cs⟩
      · rfl
      · rw [readSlotsResult, ih, setTwo]
        rw [update_of_ne (show k ≠ nameLocation l i from fun he => hk ⟨_, he.symm⟩),
          update_of_ne (show k ≠ l 0 from fun he => hk ⟨0, he.symm⟩)]
  exact h _ cs _ S

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
