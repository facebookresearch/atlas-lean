/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostNameFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.FinCases

/-!
# Extracting an occurrence word list from a clause

Visit each literal frame with the verified name-frame routine. The result is the canonical
list of names in occurrence order; the signs are omitted without interpreting any raw name as
a loop count. The clause field is reused for the output and the work space is restored.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Put the clause frame scanner's four registers at the beginning of its layout. -/
def nameFrameLayout (l : Fin 7 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (congrArg (fun k : Fin 7 => k.val) (l.injective h))⟩

/-- The single-literal reader uses the clause payload and three distinct higher work stacks. -/
def nameBodyIndices : Fin 4 ↪ Fin 7 where
  toFun i := if i = 0 then 1 else ⟨3 + i.val, by have := i.isLt; omega⟩
  inj' := by decide

/-- Compile the scan, restoring the forward orientation of its output in the clause field. -/
noncomputable def clauseNameFrames (l : Fin 7 ↪ K) : Program K Unit :=
  bind (mapFrames (nameFrameLayout l) (extractNameFrame (nameBodyIndices.trans l)))
    (fun _ => move (l 3) (l 0))

/-- The pure name-frame emitted from one literal payload. -/
def nameFramePayload (w : List Bool) : List Bool :=
  ((undelimit w).map fun p => delimit p.1).getD []

private theorem nameFramePayload_bitEncode (a : ℕ) (b : Bool) :
    nameFramePayload (bitEncode (a, b)) = delimit (encodeNat a) := by
  have he : undelimit (bitEncode (a, b)) = some (encodeNat a, [b]) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr rfl
  simp [nameFramePayload, he]

private theorem enc_frames {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = (xs.map bitEncode).flatMap delimit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs = (bitEncode x :: xs.map bitEncode).flatMap delimit
    rw [List.flatMap_cons, ih]

private theorem frame_member_length_le (rows : List (List Bool)) {w : List Bool} (h : w ∈ rows) :
    w.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil h).elim
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have h' := ih h
      omega

/-- Discarding the signs and the inner pair delimiters does not increase the encoded length. -/
theorem codeNameList_len (cs : List (ℕ × Bool)) :
    (bitEncode (cs.map Prod.fst)).length ≤ (bitEncode cs).length := by
  induction cs with
  | nil => exact le_rfl
  | cons lit cs ih =>
    obtain ⟨a, b⟩ := lit
    change (delimit (encodeNat a) ++ bitEncode (cs.map Prod.fst)).length ≤
      (delimit (delimit (encodeNat a) ++ [b]) ++ bitEncode cs).length
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

/-- The machine returns the exact ordered name list with an input-relative step bound. -/
theorem clauseNameFrames_run (l : Fin 7 ↪ K) (S : Store K) (cs : List (ℕ × Bool))
    (h₀ : S (l 0) = bitEncode cs) (hs : ∀ i : Fin 7, i ≠ 0 → S (l i) = []) :
    Works (clauseNameFrames l) (((cs.length + 1) * (7 * (S (l 0)).length + 17)) +
      ((S (l 0)).length + 1)) S (some ((), update S (l 0) (bitEncode (cs.map Prod.fst)))) := by
  let p := nameFrameLayout l
  let body := nameBodyIndices.trans l
  let N := (S (l 0)).length
  let rows := cs.map bitEncode
  let safe (T : Store K) := T (l 4) = [] ∧ T (l 5) = [] ∧ T (l 6) = []
  have outside (i : Fin 7) (hi : 4 ≤ i.val) : l i ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have he := congrArg (fun a : Fin 7 => a.val) (l.injective hj)
    have hjlt := j.isLt
    change j.val = i.val at he
    omega
  have state_safe (A T : Store K) (h : ∀ k, k ∉ Set.range p → T k = A k) : safe A → safe T := by
    rintro ⟨h₄, h₅, h₆⟩
    exact ⟨(h _ (outside 4 (by decide))).trans h₄, (h _ (outside 5 (by decide))).trans h₅,
      (h _ (outside 6 (by decide))).trans h₆⟩
  have hinput : S (p 0) = rows.flatMap delimit := h₀.trans (enc_frames cs)
  have hLen (w : List Bool) (hw : w ∈ rows) : w.length ≤ N := by
    rw [show N = (rows.flatMap delimit).length from congrArg List.length hinput]
    exact frame_member_length_le rows hw
  have hbody (w : List Bool) (hw : w ∈ rows) (Q : Store K) (hQ : safe Q)
      (h : Q (p 1) = w) :
      Works (extractNameFrame body) (4 * N + 10) Q
        (some ((), update Q (p 1) (nameFramePayload w))) := by
    obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hw
    have hr := extractNameFrame_run body Q a b h hQ.1 hQ.2.1 hQ.2.2
    rw [nameFramePayload_bitEncode]
    exact hr.mono (by
      change 4 * (Q (p 1)).length + 10 ≤ _
      rw [h]
      have hh := hLen _ hw
      omega)
  have hsize (w : List Bool) (hw : w ∈ rows) : (nameFramePayload w).length ≤ 2 * N + 1 := by
    obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hw
    rw [nameFramePayload_bitEncode, length_delimit]
    have hh := hLen _ hw
    change (delimit (encodeNat a) ++ [b]).length ≤ N at hh
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hh
    omega
  obtain ⟨T, hRun, ht₀, ht₁, ht₂, ht₃, hframe⟩ := mapFrames_run p (extractNameFrame body)
    nameFramePayload safe state_safe (4 * N + 10) N (2 * N + 1) rows hbody hsize S
      ⟨hs 4 (by decide), hs 5 (by decide), hs 6 (by decide)⟩ hinput le_rfl
      (hs 1 (by decide)) (hs 2 (by decide))
  have enc_names (ls : List (ℕ × Bool)) :
      (ls.map bitEncode).flatMap nameFramePayload = bitEncode (ls.map Prod.fst) := by
    induction ls with
    | nil => rfl
    | cons lit ls ih =>
      obtain ⟨a, b⟩ := lit
      change nameFramePayload (bitEncode (a, b)) ++ (ls.map bitEncode).flatMap nameFramePayload =
        delimit (encodeNat a) ++ bitEncode (ls.map Prod.fst)
      rw [nameFramePayload_bitEncode, ih]
  have hNames : rows.flatMap nameFramePayload = bitEncode (cs.map Prod.fst) := enc_names cs
  have hRev : T (l 3) = (bitEncode (cs.map Prod.fst)).reverse := by
    change T (l 3) = (rows.flatMap nameFramePayload).reverse ++ S (l 3) at ht₃
    rwa [hNames, hs 3 (by decide), List.append_nil] at ht₃
  have hMove := move_run (l 3) (l 0) (fun h => (by decide : (3 : Fin 7) ≠ 0) (l.injective h)) T
  change T (l 0) = [] at ht₀
  rw [hRev, ht₀, List.reverse_reverse, List.append_nil] at hMove
  have hStore : setTwo T (l 3) (l 0) [] (bitEncode (cs.map Prod.fst)) =
      update S (l 0) (bitEncode (cs.map Prod.fst)) := by
    funext k
    by_cases hk : k = l 0
    · subst k; simp [setTwo]
    rw [setTwo, update_of_ne hk, update_of_ne hk]
    by_cases he : k = l 3
    · subst k; simp [hs 3 (by decide)]
    rw [update_of_ne he]
    by_cases hkp : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hkp
      fin_cases i
      · exact (hk rfl).elim
      · exact ht₁.trans (hs 1 (by decide)).symm
      · exact ht₂.trans (hs 2 (by decide)).symm
      · exact (he rfl).elim
    · exact hframe k hkp
  rw [hStore] at hMove
  unfold clauseNameFrames
  have hRun' : Works (mapFrames p (extractNameFrame body)) ((cs.length + 1) * (7 * N + 17)) S
      (some ((), T)) := by
    have hlen : rows.length = cs.length := List.length_map bitEncode
    rw [hlen] at hRun
    refine hRun.mono ?_
    exact Nat.mul_le_mul_left _ (by omega)
  have hM : (bitEncode (cs.map Prod.fst)).length ≤ N := (codeNameList_len cs).trans_eq
    (congrArg List.length h₀).symm
  rw [List.length_reverse] at hMove
  exact (bind_some hRun' hMove).mono (Nat.add_le_add_left (Nat.add_le_add_right hM 1) _)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
