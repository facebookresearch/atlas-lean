/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseNamesMachine
public import CSLibExt.Logics.Propositional.CNF.Basic
import Mathlib.Tactic.FinCases

/-!
# Extracting all occurring names of a framed formula

Scan the clause fields and concatenate their name lists. This is the occurrence inventory before
last-occurrence deduplication, and its order is exactly the order used by `occurringVars`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The formula frame scanner occupies slots 0–3. -/
def formulaFrameLayout (l : Fin 10 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (congrArg (fun k : Fin 10 => k.val) (l.injective h))⟩

/-- The clause name scan uses the current payload in slot 1 and the high slots 4–9. -/
def nameClauseLayout (l : Fin 10 ↪ K) : Fin 7 ↪ K where
  toFun i := if i = 0 then l 1 else l ⟨3 + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro a b h
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false] at h
      have he := congrArg (fun i : Fin 10 => i.val) (l.injective h)
      change 1 = 3 + b.val at he
      omega
    · simp only [ha, hb, ite_true, ite_false] at h
      have he := congrArg (fun i : Fin 10 => i.val) (l.injective h)
      change 3 + a.val = 1 at he
      omega
    · simp only [ha, hb, ite_false] at h
      exact Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin 10 => i.val) (l.injective h)))

/-- The formula's ordered names, before duplicate elimination. -/
def formulaNameList (φ : CNF) : List ℕ := φ.flatMap fun c => c.map Prod.fst

/-- The local output function of the formula name-frame traversal. -/
def clauseNamesPayload (w : List Bool) : List Bool :=
  ((bitDecode (α := CNFClause) w).map fun c => bitEncode (c.map Prod.fst)).getD []

/-- Extract the name list of a formula in slot 0 into the reverse accumulator at slot 3. -/
noncomputable def formulaNameFrames (l : Fin 10 ↪ K) : Program K Unit :=
  mapFrames (formulaFrameLayout l) (clauseNameFrames (nameClauseLayout l))

private theorem enc_frames {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = (xs.map bitEncode).flatMap delimit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs = (bitEncode x :: xs.map bitEncode).flatMap delimit
    rw [List.flatMap_cons, ih]

private theorem clauseNamesPayload_bitEncode (c : CNFClause) :
    clauseNamesPayload (bitEncode c) = bitEncode (c.map Prod.fst) := by
  simp [clauseNamesPayload, bitDecode_bitEncode]

private theorem encoded_formulaNameList (φ : CNF) :
    (φ.map bitEncode).flatMap clauseNamesPayload = bitEncode (formulaNameList φ) := by
  have he (xs ys : List ℕ) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [enc_frames, List.map_append, List.flatMap_append]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change clauseNamesPayload (bitEncode c) ++ (φ.map bitEncode).flatMap clauseNamesPayload =
      bitEncode (c.map Prod.fst ++ formulaNameList φ)
    rw [clauseNamesPayload_bitEncode, ih, he]

private theorem frame_member_len (rows : List (List Bool)) {w : List Bool} (h : w ∈ rows) :
    w.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil h).elim
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have h' := ih h
      omega

private theorem encoded_list_count_le {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (x :: xs).length ≤ (delimit (bitEncode x) ++ bitEncode xs).length
    simp only [List.length_cons, List.length_append, length_delimit]
    omega

/-- The actual machine emits the exact framed occurrence name list, with time polynomial in the
original framed formula length. It does not construct unary strings for existing variable names. -/
theorem formulaNameFrames_run (l : Fin 10 ↪ K) (S : Store K) (φ : CNF) (N : ℕ)
    (h₀ : S (l 0) = bitEncode φ) (hN : (S (l 0)).length ≤ N)
    (he : ∀ i : Fin 10, i ≠ 0 → S (l i) = []) :
    Works (formulaNameFrames l)
      ((N + 1) * (2 * N + (N + 1) * (7 * N + 17) + (N + 1) + 6)) S
      (some ((), setTwo S (l 0) (l 3) [] (bitEncode (formulaNameList φ)).reverse)) := by
  let p := formulaFrameLayout l
  let body := nameClauseLayout l
  let safe (Q : Store K) := ∀ i : Fin 7, i ≠ 0 → Q (body i) = []
  let rows := φ.map bitEncode
  have b0 : body 0 = p 1 := rfl
  have bOther (i : Fin 7) (hi : i ≠ 0) :
      body i = l ⟨3 + i.val, by have := i.isLt; omega⟩ := by simp [body, nameClauseLayout, hi]
  have out (i : Fin 7) (hi : i ≠ 0) : body i ∉ Set.range p := by
    rintro ⟨j, hj⟩
    rw [bOther i hi] at hj
    have hh := congrArg (fun x : Fin 10 => x.val) (l.injective hj)
    have hlt := j.isLt
    have ipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    change j.val = 3 + i.val at hh
    omega
  have sSafe : safe S := by
    intro i hi
    rw [bOther i hi]
    exact he _ (fun h => by have hh := congrArg Fin.val h; change 3 + i.val = 0 at hh; omega)
  have stable (A T : Store K) (h : ∀ k, k ∉ Set.range p → T k = A k) : safe A → safe T := by
    intro ha i hi
    rw [h _ (out i hi)]
    exact ha i hi
  have hin : S (p 0) = rows.flatMap delimit := h₀.trans (enc_frames φ)
  have hw (w : List Bool) (hw' : w ∈ rows) : w.length ≤ N := by
    have h : (rows.flatMap delimit).length ≤ N := by rw [← hin]; exact hN
    exact (frame_member_len rows hw').trans h
  have hp (w : List Bool) (hw' : w ∈ rows) (Q : Store K) (hQ : safe Q) (hq : Q (p 1) = w) :
      Works (clauseNameFrames body) ((N + 1) * (7 * N + 17) + (N + 1)) Q
        (some ((), update Q (p 1) (clauseNamesPayload w))) := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw'
    have hr := clauseNameFrames_run body Q c (b0.symm ▸ hq) hQ
    rw [b0, hq] at hr
    rw [clauseNamesPayload_bitEncode]
    have hL := hw (bitEncode c) hw'
    have hCount := (encoded_list_count_le c).trans hL
    exact hr.mono (Nat.add_le_add
      (Nat.mul_le_mul (Nat.add_le_add_right hCount 1) (by omega)) (by omega))
  have houtsize (w : List Bool) (hw' : w ∈ rows) : (clauseNamesPayload w).length ≤ N := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw'
    rw [clauseNamesPayload_bitEncode]
    exact (codeNameList_len c).trans (hw _ hw')
  obtain ⟨T, hRun, hT₀, hT₁, hT₂, hT₃, hFrame⟩ :=
    mapFrames_run p (clauseNameFrames body) clauseNamesPayload safe stable
      ((N + 1) * (7 * N + 17) + (N + 1)) N N rows hp houtsize
      S sSafe hin hN (he 1 (by decide)) (he 2 (by decide))
  have hCount : rows.length ≤ N := by
    change (φ.map bitEncode).length ≤ N
    rw [List.length_map]
    rw [h₀] at hN
    exact (encoded_list_count_le φ).trans hN
  have hSteps := Nat.mul_le_mul_right (N + ((N + 1) * (7 * N + 17) + (N + 1)) + N + 6)
    (Nat.add_le_add_right hCount 1)
  change T (l 3) = (rows.flatMap clauseNamesPayload).reverse ++ S (l 3) at hT₃
  have hh : rows.flatMap clauseNamesPayload = bitEncode (formulaNameList φ) :=
    encoded_formulaNameList φ
  rw [he 3 (by decide), List.append_nil, hh] at hT₃
  change T (l 0) = [] at hT₀
  change T (l 1) = [] at hT₁
  change T (l 2) = [] at hT₂
  have hStore : T = setTwo S (l 0) (l 3) [] (bitEncode (formulaNameList φ)).reverse := by
    have ne {i j : Fin 10} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
    funext k
    by_cases hk : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hk
      fin_cases i
      · change T (l 0) = setTwo S (l 0) (l 3) [] _ (l 0)
        rw [hT₀]
        simp [setTwo, ne (show (0 : Fin 10) ≠ 3 by decide)]
      · change T (l 1) = setTwo S (l 0) (l 3) [] _ (l 1)
        rw [hT₁]
        simp [setTwo, ne (show (1 : Fin 10) ≠ 0 by decide),
          ne (show (1 : Fin 10) ≠ 3 by decide), he 1 (by decide)]
      · change T (l 2) = setTwo S (l 0) (l 3) [] _ (l 2)
        rw [hT₂]
        simp [setTwo, ne (show (2 : Fin 10) ≠ 0 by decide),
          ne (show (2 : Fin 10) ≠ 3 by decide), he 2 (by decide)]
      · change T (l 3) = setTwo S (l 0) (l 3) [] _ (l 3)
        rw [hT₃]
        simp [setTwo]
    · have h0 : k ≠ l 0 := fun e => hk ⟨0, e.symm⟩
      have h3 : k ≠ l 3 := fun e => hk ⟨3, e.symm⟩
      rw [hFrame k hk, setTwo, update_of_ne h3, update_of_ne h0]
  rw [hStore] at hRun
  refine hRun.mono (hSteps.trans ?_)
  apply Nat.mul_le_mul_left
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
