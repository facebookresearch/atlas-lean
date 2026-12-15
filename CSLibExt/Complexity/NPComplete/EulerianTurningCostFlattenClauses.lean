/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap
public import CSLibExt.Logics.Propositional.CNF.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun
import Mathlib.Tactic.FinCases

/-!
# Flattening clause frames in canonical literal order

The original CNF stream has a frame for each clause. Keeping the clause's entire payload but
omitting its outer delimiters emits exactly the concatenation of the original literal frames.
An iteration never decodes an input name or expands it to an unbounded count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Visit each clause payload and put it into the reverse accumulator unchanged. -/
noncomputable def flattenClauseFrames (l : Fin 4 ↪ K) : Program K Unit := mapFrames l (pure ())

-- The canonical list word is the concatenation of its complete payload frames.
theorem enc_frames {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = (xs.map bitEncode).flatMap delimit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs = (bitEncode x :: xs.map bitEncode).flatMap delimit
    rw [List.flatMap_cons, ih]

private theorem flattenWords_eq (φ : CNF) : (φ.map bitEncode).flatMap id = bitEncode φ.flatten := by
  have henc {α : Type} [BitstringEncoding α] (xs ys : List α) :
      bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [enc_frames, List.map_append, List.flatMap_append]
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change bitEncode c ++ (φ.map bitEncode).flatMap id = bitEncode (c ++ φ.flatten)
    rw [henc, ih]

private theorem payload_length_le (rows : List (List Bool)) {w : List Bool} (hw : w ∈ rows) :
    w.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil hw).elim
  | cons row rows ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hw with rfl | h
    · omega
    · have h' := ih h
      omega

/-- The actual scanner writes the exact flattened literal encoding and restores every stack
other than the source input and reverse accumulator. -/
theorem flattenClauseFrames_run (l : Fin 4 ↪ K) (S : Store K) (φ : CNF) (N : ℕ)
    (hx : S (l 0) = bitEncode φ) (hN : (S (l 0)).length ≤ N)
    (hp : S (l 1) = []) (ht : S (l 2) = []) :
    Works (flattenClauseFrames l) ((N + 1) * (2 * N + 7)) S
      (some ((), setTwo S (l 0) (l 3) [] ((bitEncode φ.flatten).reverse ++ S (l 3)))) := by
  let rows := φ.map bitEncode
  have h₀ : S (l 0) = rows.flatMap delimit := hx.trans (enc_frames φ)
  have hb (w : List Bool) (_ : w ∈ rows) (T : Store K) (_ : True) (hw : T (l 1) = w) :
      Works (pure ()) 1 T (some ((), update T (l 1) (id w))) := by
    simpa only [id_eq, ← hw, update_eq_self] using pure_run () T
  have hd (w : List Bool) (hw : w ∈ rows) : (id w).length ≤ N :=
    (payload_length_le rows hw).trans (h₀ ▸ hN)
  obtain ⟨T, h, ht₀, ht₁, ht₂, ht₃, hf⟩ := mapFrames_run l (pure ()) id (fun _ => True)
    (fun _ _ _ _ => trivial) 1 N N rows hb hd S trivial h₀ hN hp ht
  have hm : rows.length ≤ N := (frameCount_le rows).trans (h₀ ▸ hN)
  have ht₃' : T (l 3) = (bitEncode φ.flatten).reverse ++ S (l 3) := by
    rw [ht₃, show rows.flatMap id = bitEncode φ.flatten from flattenWords_eq φ]
  have hT : T = setTwo S (l 0) (l 3) [] ((bitEncode φ.flatten).reverse ++ S (l 3)) := by
    funext k
    by_cases hk : k ∈ Set.range l
    · obtain ⟨i, rfl⟩ := hk
      fin_cases i
      · exact ht₀.trans (by simp [setTwo])
      · exact ht₁.trans (by simp [setTwo, hp])
      · exact ht₂.trans (by simp [setTwo, ht])
      · exact ht₃'.trans (by simp [setTwo])
    · have h0 : k ≠ l 0 := fun e => hk ⟨0, e.symm⟩
      have h3 : k ≠ l 3 := fun e => hk ⟨3, e.symm⟩
      rw [hf k hk, setTwo, update_of_ne h3, update_of_ne h0]
  rw [hT] at h
  refine h.mono ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1)).trans ?_)
  apply Nat.mul_le_mul_left
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
