/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingSizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun

/-!
# Framing the ring-size metadata for one compact name

The size table has one entry per compact name. Each entry holds a framed unary count, suitable
for the later bounded graph traversal. The frame program preserves the occurrence table and
restores its scratch stacks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Place the read-only raw occurrence list at 4, query at 1, and generated count at 14. -/
def ringSizeScanIndices : Fin 12 ↪ Fin 16 where
  toFun i := match i.val with
    | 0 => 4
    | 1 => 1
    | 2 => 12
    | 3 => 13
    | 11 => 14
    | _ => ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by decide

/-- The selected variable's frame, with size represented in unary. -/
def ringSizeFrame (rows : List (List Bool)) (q : List Bool) : List Bool :=
  delimit (cnt true (2 * numWordMatches q rows + 1))

/-- Clear the query, frame the size, and return the forward count frame in the payload stack. -/
noncomputable def finishRingSizeFrame (l : Fin 16 ↪ K) : Program K Unit :=
  bind (clear (l 1)) fun _ => bind (frame (l 14) (l 15)) fun _ => move (l 15) (l 1)

/-- Produce one ring-size frame in place of a variable-name payload. -/
noncomputable def ringSizeScanPayload (l : Fin 16 ↪ K) : Program K Unit :=
  bind (countRingSize (ringSizeScanIndices.trans l)) (fun _ => finishRingSizeFrame l)

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 16} (l : Fin 16 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- The framing phase changes only the payload; the underlying unary count is consumed. -/
theorem finishRingSizeFrame_run (l : Fin 16 ↪ K) (S : Store K) (m : ℕ)
    (h₁₄ : S (l 14) = []) (h₁₅ : S (l 15) = []) :
    Works (finishRingSizeFrame l) ((S (l 1)).length + 3 * m + 4)
      (update S (l 14) (cnt true m)) (some ((), update S (l 1) (delimit (cnt true m)))) := by
  let V := update S (l 14) (cnt true m)
  let A := update V (l 1) []
  let f := delimit (cnt true m)
  let T := setTwo A (l 14) (l 15) [] f.reverse
  have ne {i j : Fin 16} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  have hv1 : V (l 1) = S (l 1) := update_of_ne (ne (by decide)) _ _
  have hClear := clear_run (l 1) V
  rw [hv1] at hClear
  have ha14 : A (l 14) = cnt true m :=
    (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have ha15 : A (l 15) = [] := by simp [A, V, h₁₅]
  have hFrame := frame_run (l 14) (l 15) (ne (by decide)) A
  rw [ha14, ha15, List.append_nil] at hFrame
  have ht15 : T (l 15) = f.reverse := update_self _ _ _
  have ht1 : T (l 1) = [] := by simp [T, A, setTwo]
  have hMove := move_run (l 15) (l 1) (ne (by decide)) T
  rw [ht15, ht1, List.reverse_reverse, List.append_nil, List.length_reverse] at hMove
  have hs : setTwo T (l 15) (l 1) [] f = update S (l 1) f := by
    funext k
    by_cases h1 : k = l 1
    · subst k; simp [setTwo]
    by_cases h14 : k = l 14
    · subst k; simp [setTwo, T, h₁₄]
    by_cases h15 : k = l 15
    · subst k; simp [setTwo, h₁₅]
    simp only [T, A, V, setTwo, update_of_ne h1, update_of_ne h14, update_of_ne h15]
  rw [hs] at hMove
  have hf : f.length = 2 * m + 1 := by simp [f, length_delimit, cnt]
  rw [hf] at hMove
  have h := bind_some (q := fun _ => bind (frame (l 14) (l 15)) (fun _ => move (l 15) (l 1)))
    hClear (bind_some (q := fun _ => move (l 15) (l 1)) hFrame hMove)
  refine h.mono ?_
  simp only [cnt, List.length_replicate]
  omega

/-- Count and frame the exact ring-size payload with a bound in the table and query bit lengths. -/
theorem ringSizeScanPayload_run (l : Fin 16 ↪ K) (S : Store K) (rows : List (List Bool))
    (q : List Bool) (N Q : ℕ) (h₄ : S (l 4) = rows.flatMap delimit)
    (hN : (S (l 4)).length ≤ N) (h₁ : S (l 1) = q) (hQ : q.length ≤ Q)
    (he : ∀ i : Fin 16, 5 ≤ i.val → S (l i) = []) :
    Works (ringSizeScanPayload l) ((N + 1) * (5 * N + 12) + 13 * N + Q + 16) S
      (some ((), update S (l 1) (ringSizeFrame rows q))) := by
  let p := ringSizeScanIndices.trans l
  have hpos : ∀ i : Fin 12, 4 ≤ i.val → 5 ≤ (ringSizeScanIndices i).val := by decide
  have hp (i : Fin 12) (hi : 4 ≤ i.val) : S (p i) = [] := he _ (hpos i hi)
  have hc := countRingSize_run p S rows q N h₄ hN h₁ hp
  have hf := finishRingSizeFrame_run l S (2 * numWordMatches q rows + 1)
    (he 14 (by decide)) (he 15 (by decide))
  have h := bind_some (q := fun _ => finishRingSizeFrame l) hc hf
  refine h.mono ?_
  have hRows : rows.length ≤ N := by
    rw [h₄] at hN
    exact (frameCount_le rows).trans hN
  have hcount : numWordMatches q rows ≤ N := (List.length_filter_le _ _).trans hRows
  rw [h₁]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
