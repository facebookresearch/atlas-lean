/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseLoadedRun

/-!
# Restoring the clause-preparation work space

After the renderer prepends the complete reverse word to the empty accumulator, clear the
three shifted name registers and reverse that word into the original clause field. This frame
proof is independent of how the contents of the word were generated.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

omit [DecidableEq K] in
private theorem slot_ne {a b : Fin 12} (l : Fin 12 ↪ K) (h : a ≠ b) : l a ≠ l b :=
  fun he => h (l.injective he)

/-- The finishing program updates only the original clause field, with time in all three
stored name lengths and the generated word length. -/
theorem finishClause_run (l : Fin 12 ↪ K) (cs : List (ℕ × Bool)) (S U : Store K)
    (hU : ClauseLoaded l cs S U) (hempty : ∀ i : Fin 12, i ≠ 0 → S (l i) = [])
    (B : ℕ) (hLen : ∀ i : Fin 3, (U (clauseRegister l i)).length ≤ B) (word : List Bool) :
    Works (finishClause l) (3 * (B + 1) + (word.length + 1)) (update U (l 11) word.reverse)
      (some ((), update S (l 0) word)) := by
  let V := update U (l 11) word.reverse
  let V₃ := update V (l 3) []
  let V₄ := update V₃ (l 4) []
  let V₅ := update V₄ (l 5) []
  have hc₃ := clear_run (l 3) V
  have hc₄ := clear_run (l 4) V₃
  have hc₅ := clear_run (l 5) V₄
  have atSlot (A : Store K) (i j : Fin 12) (w : List Bool) :
      update A (l j) w (l i) = if i = j then w else A (l i) := by
    by_cases h : i = j
    · subst i; simp
    · rw [update_of_ne (slot_ne l h), ite_eq_right h]
  have hV11 : V₅ (l 11) = word.reverse := by simp [V₅, V₄, V₃, V]
  have hV0 : V₅ (l 0) = [] := by simp [V₅, V₄, V₃, V, hU.low 0 (by decide)]
  have hMove := move_run (l 11) (l 0) (slot_ne l (by decide)) V₅
  rw [hV11, hV0, List.reverse_reverse, List.append_nil] at hMove
  have hOutput : setTwo V₅ (l 11) (l 0) [] word = update S (l 0) word := by
    funext k
    by_cases hk : k ∈ Set.range l
    · obtain ⟨i, rfl⟩ := hk
      fin_cases i <;> simp [setTwo, V₅, V₄, V₃, V, hU.low, hU.high, hempty]
    · have ne (i : Fin 12) : k ≠ l i := fun he => hk ⟨i, he.symm⟩
      simp only [setTwo, V₅, V₄, V₃, V, update_of_ne (ne _), hU.unmodified k hk]
  rw [hOutput] at hMove
  have hb₃ : (U (l 3)).length ≤ B := hLen 0
  have hb₄ : (U (l 4)).length ≤ B := hLen 1
  have hb₅ : (U (l 5)).length ≤ B := hLen 2
  have h₃ : (V (l 3)).length ≤ B := by
    simpa [V] using hb₃
  have h₄ : (V₃ (l 4)).length ≤ B := by
    simpa [V₃, V] using hb₄
  have h₅ : (V₄ (l 5)).length ≤ B := by
    simpa [V₄, V₃, V] using hb₅
  unfold finishClause
  refine (bind_some hc₃ (bind_some hc₄ (bind_some hc₅ hMove))).mono ?_
  rw [List.length_reverse]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
