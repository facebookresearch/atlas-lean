/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseRowMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackReadFields
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords
import Mathlib.Tactic.FinCases

/-!
# Loading and emitting one clause's edge block

Consume exactly six unary endpoint frames, emit the three canonical edge rows, and clear all
six label registers. The next clause's frames and all unrelated registers remain untouched.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The six input registers, in incoming/outgoing order for each corner. -/
def clauseInputRegisters (l : Fin 13 ↪ K) : List K := [l 2, l 3, l 4, l 5, l 6, l 7]

/-- The six framed count payloads belonging to one clause. -/
def clauseInputPayloads (z : Fin 6 → ℕ) : List (List Bool) :=
  [cnt true (z 0), cnt true (z 1), cnt true (z 2), cnt true (z 3), cnt true (z 4), cnt true (z 5)]

/-- The row printer runs on the labels and the edge accumulator, after the input/scratch. -/
def clausePrintLayout (l : Fin 13 ↪ K) : Fin 11 ↪ K :=
  ⟨fun i => l ⟨2 + i.val, by have := i.isLt; omega⟩, fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg (fun j : Fin 13 => j.val) (l.injective h)))⟩

/-- Read one six-label block at 0, append its edge rows to 12, and restore the workspace. -/
noncomputable def emitClauseBlock (l : Fin 13 ↪ K) : Program K Unit :=
  bind (readFrameFields (l 0) (l 1) (clauseInputRegisters l)) fun _ =>
    bind (emitClauseRows (clausePrintLayout l)) fun _ => clearWords (clauseInputRegisters l)

/-- The exact bound charges the input scan, three row writes and cleanup of all labels. -/
def clauseBlockBound (L G : ℕ) : ℕ :=
  6 * (L + 2) + 1 + 3 * (2 * (G * (2 * G + 3) + 6 * G + 5) + 3) + 6 * G + 7

/-- A complete actual clause pass consumes exactly the six frames for this clause. The dependent
slot choices are all finite and no output row affects how the next input word is decoded. -/
theorem emitClauseBlock_run (l : Fin 13 ↪ K) (S : Store K) (z : Fin 6 → ℕ)
    (tail : List (List Bool)) (L G : ℕ) (hG : ∀ i, z i ≤ G)
    (h₀ : S (l 0) = (clauseInputPayloads z ++ tail).flatMap delimit) (hL : (S (l 0)).length ≤ L)
    (he : ∀ i : Fin 13, 1 ≤ i.val → i.val < 12 → S (l i) = []) :
    Works (emitClauseBlock l) (clauseBlockBound L G) S
      (some ((), setTwo S (l 0) (l 12) (tail.flatMap delimit)
        ((bitEncode (clauseEdgeRows z)).reverse ++ S (l 12)))) := by
  let r := clauseInputRegisters l
  let p := clausePrintLayout l
  let T := putFrameFields (update S (l 0) (tail.flatMap delimit)) r (clauseInputPayloads z)
  let w := (bitEncode (clauseEdgeRows z)).reverse
  let U := update T (l 12) (w ++ T (l 12))
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hr (k : K) (hk : k ∈ r) : S k = [] := by
    simp only [r, clauseInputRegisters, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> exact he _ (by decide) (by decide)
  have hRead := readFrameFields_run (l 0) (l 1) r S (clauseInputPayloads z) tail L
    (ne (by decide)) (by simp [r, clauseInputRegisters]) (by simp [r, clauseInputRegisters])
    (by simp [r, clauseInputRegisters]) rfl h₀ hL hr (he 1 (by decide) (by decide))
  have hFields (i : Fin 6) : T (p (i.castLE (by decide))) = cnt true (z i) := by
    fin_cases i
    · change T (l 2) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · change T (l 3) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · change T (l 4) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · change T (l 5) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · change T (l 6) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · change T (l 7) = _
      simp [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads]
  have htWork (i : Fin 11) (hi : 6 ≤ i.val) (hi' : i.val < 10) : T (p i) = [] := by
    let j : Fin 13 := ⟨2 + i.val, by have := i.isLt; omega⟩
    have hj (k : Fin 13) (hk : k.val ≤ 7) : l j ≠ l k := by
      apply ne
      intro h
      have h' := congrArg Fin.val h
      change 2 + i.val = k.val at h'
      omega
    change T (l j) = []
    simp only [T, r, putFrameFields, clauseInputRegisters, clauseInputPayloads,
      update_of_ne (hj 0 (by decide)), update_of_ne (hj 2 (by decide)),
      update_of_ne (hj 3 (by decide)), update_of_ne (hj 4 (by decide)),
      update_of_ne (hj 5 (by decide)), update_of_ne (hj 6 (by decide)),
      update_of_ne (hj 7 (by decide))]
    exact he j (by dsimp [j]; omega) (by dsimp [j]; omega)
  have hEmit := emitClauseRows_run p T z G hG hFields htWork
  have heLen (i : Fin 6) : (U (p (i.castLE (by decide)))).length = z i := by
    have hne : p (i.castLE (by decide)) ≠ l 12 := by
      apply ne
      intro h
      have hh := congrArg Fin.val h
      have hi := i.isLt
      change 2 + i.val = 12 at hh
      omega
    have h := (update_of_ne hne (w ++ T (l 12)) T).trans (hFields i)
    change U (p (i.castLE (by decide))) = cnt true (z i) at h
    simp [h, cnt]
  have hClear := clearWords_run r U
  have hClearBound : clearWordsBound r U ≤ 6 * G + 7 := by
    have h0 := heLen 0
    have h1 := heLen 1
    have h2 := heLen 2
    have h3 := heLen 3
    have h4 := heLen 4
    have h5 := heLen 5
    change (U (l 2)).length = z 0 at h0
    change (U (l 3)).length = z 1 at h1
    change (U (l 4)).length = z 2 at h2
    change (U (l 5)).length = z 3 at h3
    change (U (l 6)).length = z 4 at h4
    change (U (l 7)).length = z 5 at h5
    simp only [clearWordsBound, r, clauseInputRegisters, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5]
    have := hG 0; have := hG 1; have := hG 2; have := hG 3; have := hG 4; have := hG 5
    omega
  have hOut : clearWordsStore r U =
      setTwo S (l 0) (l 12) (tail.flatMap delimit) (w ++ S (l 12)) := by
    funext k
    by_cases hk : k ∈ r
    · rw [clearWordsStore, ite_eq_left hk]
      simp only [r, clauseInputRegisters, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [setTwo, he 2 (by decide) (by decide)]
      · simp [setTwo, he 3 (by decide) (by decide)]
      · simp [setTwo, he 4 (by decide) (by decide)]
      · simp [setTwo, he 5 (by decide) (by decide)]
      · simp [setTwo, he 6 (by decide) (by decide)]
      · simp [setTwo, he 7 (by decide) (by decide)]
    rw [clearWordsStore, ite_eq_right hk]
    have hn (i : Fin 13) (hi : l i ∈ r) : k ≠ l i := fun e => hk (e.symm ▸ hi)
    have hn₂ := hn 2 (by simp [r, clauseInputRegisters])
    have hn₃ := hn 3 (by simp [r, clauseInputRegisters])
    have hn₄ := hn 4 (by simp [r, clauseInputRegisters])
    have hn₅ := hn 5 (by simp [r, clauseInputRegisters])
    have hn₆ := hn 6 (by simp [r, clauseInputRegisters])
    have hn₇ := hn 7 (by simp [r, clauseInputRegisters])
    by_cases h12 : k = l 12
    · subst k; simp [U, T, r, setTwo, putFrameFields, clauseInputRegisters, clauseInputPayloads]
    · simp only [U, T, r, setTwo, putFrameFields, clauseInputRegisters, clauseInputPayloads,
        update_of_ne hn₂, update_of_ne hn₃, update_of_ne hn₄, update_of_ne hn₅, update_of_ne hn₆,
        update_of_ne hn₇, update_of_ne h12]
  rw [hOut] at hClear
  have h := bind_some (q := fun _ => bind (emitClauseRows p) (fun _ => clearWords r)) hRead
    (bind_some (q := fun _ => clearWords r) hEmit (hClear.mono hClearBound))
  refine h.mono ?_
  simp only [clauseBlockBound, r, clauseInputRegisters, List.length_cons, List.length_nil]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
