/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPrepareClauseRun
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap
import Mathlib.Tactic.FinCases

/-!
# Preparing the whole framed formula on the machine

The clauses are the outer frames on the input stack. Run the verified short-clause preparation
on each payload, accumulating the canonical prepared syntax in reverse. The bound accounts for
both the original framed bits and the generated padding clauses. This stage starts after the
canonical SAT token and width check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- A standalone prepared clause payload is expanded into a canonical encoded clause list. -/
def preparePayload (w : List Bool) : List Bool :=
  ((bitDecode (α := CNFClause) w).map (fun c => bitEncode (prepareClause c))).getD []

/-- Give the body the payload stack at slot 1 and the eleven work registers after slot 3. -/
def preparePayloadLayout (l : Fin 15 ↪ K) : Fin 12 ↪ K where
  toFun i := if i = 0 then l 1 else l ⟨3 + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro a b h
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false] at h
      have he := congrArg (fun i : Fin 15 => i.val) (l.injective h)
      change 1 = 3 + b.val at he
      omega
    · simp only [ha, hb, ite_true, ite_false] at h
      have he := congrArg (fun i : Fin 15 => i.val) (l.injective h)
      change 3 + a.val = 1 at he
      omega
    · simp only [ha, hb, ite_false] at h
      exact Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin 15 => i.val) (l.injective h)))

/-- Consume the canonical clause list in stack 0 and emit the prepared clause list in reverse
onto stack 3. The bounded clause routine works in place on each payload. -/
noncomputable def prepareClauseFrames (l : Fin 15 ↪ K) : Program K Unit :=
  mapFrames (shiftedLayout l 0 4 (by decide)) (prepareClauseProgram (preparePayloadLayout l))

private theorem encodeList_frames {A : Type} [BitstringEncoding A] (xs : List A) :
    bitEncode xs = (xs.map bitEncode).flatMap delimit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs = (bitEncode x :: xs.map bitEncode).flatMap delimit
    rw [List.flatMap_cons, ih]

private theorem preparePayload_encode (c : CNFClause) : preparePayload (bitEncode c) =
    bitEncode (prepareClause c) := by simp [preparePayload, bitDecode_bitEncode]

private theorem prepared_frames_eq (φ : CNF) :
    (φ.map bitEncode).flatMap preparePayload = bitEncode (prepareFormula φ) := by
  have he (xs ys : CNF) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [encodeList_frames, List.map_append, List.flatMap_append]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change preparePayload (bitEncode c) ++ (φ.map bitEncode).flatMap preparePayload =
      bitEncode (prepareClause c ++ prepareFormula φ)
    rw [preparePayload_encode, ih, he]

private theorem frame_member_length_le (rows : List (List Bool)) (x : List Bool) (hx : x ∈ rows) :
    x.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a rows ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have hh := ih hx
      omega

private theorem frame_count_le_length (rows : List (List Bool)) :
    rows.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, length_delimit]
    omega

/-- Given a canonical framed 3SAT formula, the machine prepares every clause in a polynomial
number of actual `TM2` steps. Here `N` bounds the length of the input frame list, not a variable
name's numerical value. The result is the exact reversed prepared encoding. -/
theorem prepareClauseFrames_run (l : Fin 15 ↪ K) (S : Store K) (φ : CNF) (N : ℕ)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (h₀ : S (l 0) = bitEncode φ) (hN : (S (l 0)).length ≤ N)
    (hEmpty : ∀ i : Fin 15, i ≠ 0 → S (l i) = []) :
    Works (prepareClauseFrames l)
      ((N + 1) * (N + (1000 * (N + 1) + 5000) + (200 * N + 1000) + 6)) S
      (some ((), setTwo S (l 0) (l 3) [] (bitEncode (prepareFormula φ)).reverse)) := by
  let frames := shiftedLayout l 0 4 (by decide)
  let payload := preparePayloadLayout l
  let safe (Q : Store K) := ∀ j : Fin 12, j ≠ 0 → Q (payload j) = []
  have he0 : payload 0 = frames 1 := rfl
  have hwork (j : Fin 12) (hj : j ≠ 0) :
      payload j = l ⟨3 + j.val, by have := j.isLt; omega⟩ := by
    simp [payload, preparePayloadLayout, hj]
  have hSafe : safe S := by
    intro j hj
    rw [hwork j hj]
    exact hEmpty _ (fun h => by
      have hh := congrArg Fin.val h
      change 3 + j.val = 0 at hh
      omega)
  have hFrame (j : Fin 12) (hj : j ≠ 0) : payload j ∉ Set.range frames := by
    rintro ⟨i, hi⟩
    rw [hwork j hj] at hi
    have ht := congrArg (fun q : Fin 15 => q.val) (l.injective hi)
    have hi' := i.isLt
    have hj' : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    change 0 + i.val = 3 + j.val at ht
    omega
  have hfSafe (Q T : Store K) (h : ∀ k, k ∉ Set.range frames → T k = Q k) : safe Q → safe T := by
    intro hq j hj
    rw [h _ (hFrame j hj)]
    exact hq j hj
  let rows := φ.map bitEncode
  have hinput : S (frames 0) = rows.flatMap delimit := h₀.trans (encodeList_frames φ)
  have hwsize (w : List Bool) (hw' : w ∈ rows) : w.length ≤ N :=
    (frame_member_length_le rows w hw').trans (hinput ▸ hN)
  have hbody (w : List Bool) (hw' : w ∈ rows) (Q : Store K) (hQ : safe Q)
      (hq : Q (frames 1) = w) :
      Works (prepareClauseProgram payload) (1000 * (N + 1) + 5000) Q
        (some ((), update Q (frames 1) (preparePayload w))) := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw'
    have hr := prepareClauseProgram_run payload Q c (hw c hc) (he0.symm ▸ hq) hQ
    rw [he0, hq] at hr
    rw [preparePayload_encode]
    exact hr.mono (by have := hwsize (bitEncode c) (List.mem_map_of_mem hc); omega)
  have hsize (w : List Bool) (hw' : w ∈ rows) : (preparePayload w).length ≤ 200 * N + 1000 := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw'
    rw [preparePayload_encode]
    have h := preparedClauseWord_length_le c (hw c hc)
    have hn := hwsize (bitEncode c) (List.mem_map_of_mem hc)
    omega
  obtain ⟨T, hrun, he₀, he₁, he₂, hT, hOutside⟩ :=
    mapFrames_run frames (prepareClauseProgram payload)
    preparePayload safe hfSafe (1000 * (N + 1) + 5000) N (200 * N + 1000)
    rows hbody hsize S hSafe hinput hN (hEmpty 1 (by decide)) (hEmpty 2 (by decide))
  have hrows : rows.length ≤ N := (frame_count_le_length rows).trans (hinput ▸ hN)
  have hmul := Nat.mul_le_mul_right (N + (1000 * (N + 1) + 5000) + (200 * N + 1000) + 6)
    (Nat.add_le_add_right hrows 1)
  change T (l 0) = [] at he₀
  change T (l 1) = [] at he₁
  change T (l 2) = [] at he₂
  change T (l 3) = (rows.flatMap preparePayload).reverse ++ S (l 3) at hT
  rw [hEmpty 3 (by decide), List.append_nil, prepared_frames_eq] at hT
  have hStore : T = setTwo S (l 0) (l 3) [] (bitEncode (prepareFormula φ)).reverse := by
    have ne {i j : Fin 15} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
    funext k
    by_cases hk : k ∈ Set.range frames
    · obtain ⟨i, rfl⟩ := hk
      fin_cases i
      · change T (l 0) = setTwo S (l 0) (l 3) [] _ (l 0)
        rw [he₀]
        simp [setTwo, ne (show (0 : Fin 15) ≠ 3 by decide)]
      · change T (l 1) = setTwo S (l 0) (l 3) [] _ (l 1)
        rw [he₁]
        simp [setTwo, ne (show (1 : Fin 15) ≠ 0 by decide),
          ne (show (1 : Fin 15) ≠ 3 by decide), hEmpty 1 (by decide)]
      · change T (l 2) = setTwo S (l 0) (l 3) [] _ (l 2)
        rw [he₂]
        simp [setTwo, ne (show (2 : Fin 15) ≠ 0 by decide),
          ne (show (2 : Fin 15) ≠ 3 by decide), hEmpty 2 (by decide)]
      · change T (l 3) = setTwo S (l 0) (l 3) [] _ (l 3)
        rw [hT]
        simp [setTwo]
    · have h0 : k ≠ l 0 := fun e => hk ⟨0, e.symm⟩
      have h3 : k ≠ l 3 := fun e => hk ⟨3, e.symm⟩
      rw [hOutside k hk, setTwo, update_of_ne h3, update_of_ne h0]
  rw [hStore] at hrun
  exact hrun.mono hmul

/-- After prepending the generated nested frames, the output length is still linear in the
canonical original formula's length. This counts input frame delimiters, not numeric names. -/
theorem preparedFormulaWord_length_le (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (bitEncode (prepareFormula φ)).length ≤ 1200 * (bitEncode φ).length := by
  have encAppend (xs ys : CNF) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [encodeList_frames, List.map_append, List.flatMap_append]
  induction φ with
  | nil => exact Nat.le_refl 0
  | cons c φ ih =>
    have hc := preparedClauseWord_length_le c (hw c (by simp))
    have ht := ih (fun d hd => hw d (by simp [hd]))
    change (bitEncode (prepareClause c ++ prepareFormula φ)).length ≤
      1200 * (delimit (bitEncode c) ++ bitEncode φ).length
    rw [encAppend, List.length_append, List.length_append, length_delimit]
    omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
