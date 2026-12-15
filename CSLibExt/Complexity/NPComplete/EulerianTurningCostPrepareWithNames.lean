/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostPrepareFormulaMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCompactNamesMachine

/-!
# Preparing the formula and its name tables together

Prepare all clauses, make one copy of the complete prepared encoding, then construct the two
name tables from the working copy. The original formula field is consumed. The complete
prepared formula stays available for printing clause edges and matching occurrence ranks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open ClausePreparation StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The input is a canonical width-at-most-three formula. The live output slots are 11
(occurrence words), 12 (compact names), and 15 (prepared formula). -/
noncomputable def prepareWithNames (l : Fin 17 ↪ K) : Program K Unit :=
  bind (prepareClauseFrames ((Fin.castLEEmb (by decide : 15 ≤ 17)).trans l)) fun _ =>
    bind (move (l 3) (l 0)) fun _ =>
      bind (copy (l 0) (l 15) (l 16)) fun _ =>
        formulaCompactNames ((Fin.castLEEmb (by decide : 13 ≤ 17)).trans l)

/-- A step budget in the original canonical word length and a bound on the prepared length. -/
def prepareWithNamesBound (N M : ℕ) : ℕ :=
  (N + 1) * (N + (1000 * (N + 1) + 5000) + (200 * N + 1000) + 6) + 3 * M + 3 +
    ((M + 1) * (2 * M + (M + 1) * (7 * M + 17) + (M + 1) + 6) +
      (M + 1) * (7 * M + 9 + (M + 1) * (5 * M + 12)) + 4 * M + 4)

/-- The full preparation pass preserves the exact prepared list and both name tables.
A linear prepared-length bound is sufficient for its polynomial running time. -/
theorem prepareWithNames_run (l : Fin 17 ↪ K) (S : Store K) (φ : CNF) (N : ℕ)
    (h₀ : S (l 0) = bitEncode φ) (hN : (S (l 0)).length ≤ N)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (he : ∀ j : Fin 17, j ≠ 0 → S (l j) = []) :
    Works (prepareWithNames l) (prepareWithNamesBound N (1200 * N)) S
      (some ((), setTwo (setTwo S (l 0) (l 15) [] (bitEncode (prepareFormula φ)))
        (l 11) (l 12) (bitEncode (formulaNameList (prepareFormula φ)))
          (bitEncode (occurringVars (prepareFormula φ))))) := by
  let p := (Fin.castLEEmb (by decide : 15 ≤ 17)).trans l
  let q := (Fin.castLEEmb (by decide : 13 ≤ 17)).trans l
  let w := bitEncode (prepareFormula φ)
  let T := setTwo S (l 0) (l 3) [] w.reverse
  let U := update S (l 0) w
  let V := update U (l 15) w
  have ne {i j : Fin 17} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hS (j : Fin 15) (hj : j ≠ 0) : S (p j) = [] :=
    he _ (fun e => hj (Fin.ext (congrArg (fun k : Fin 17 => k.val) e)))
  have hPrep := prepareClauseFrames_run p S φ N hw h₀ hN hS
  have hLen : w.length ≤ 1200 * N :=
    (preparedFormulaWord_length_le φ hw).trans (Nat.mul_le_mul_left _ (h₀ ▸ hN))
  have hT3 : T (l 3) = w.reverse := update_self _ _ _
  have hT0 : T (l 0) = [] := by simp [T, setTwo]
  have hClear : setTwo T (l 3) (l 0) [] w = U := by
    funext k
    by_cases hk₀ : k = l 0
    · subst k; simp [setTwo, U]
    by_cases hk₃ : k = l 3
    · subst k; simp [setTwo, U, he 3 (by decide)]
    simp only [setTwo, T, U, update_of_ne hk₀, update_of_ne hk₃]
  have hMove := move_run (l 3) (l 0) (ne (by decide)) T
  rw [hT3, hT0, List.reverse_reverse, List.append_nil, List.length_reverse, hClear] at hMove
  have hu0 : U (l 0) = w := update_self _ _ _
  have hu15 : U (l 15) = [] := by simp [U, he 15 (by decide)]
  have hu16 : U (l 16) = [] := by simp [U, he 16 (by decide)]
  have hCopy := copy_run (l 0) (l 15) (l 16) (ne (by decide)) (ne (by decide))
    (ne (by decide)) U hu16
  rw [hu0, hu15, List.append_nil] at hCopy
  have hv0 : V (q 0) = w := (update_of_ne (ne (by decide)) _ _).trans hu0
  have hvWork (j : Fin 13) (hj : j ≠ 0) : V (q j) = [] := by
    have j0 : Fin.castLEEmb (by decide : 13 ≤ 17) j ≠ 0 := fun e =>
      hj (Fin.ext (congrArg (fun k : Fin 17 => k.val) e))
    have j15 : Fin.castLEEmb (by decide : 13 ≤ 17) j ≠ 15 := by
      intro e
      have hn := congrArg (fun k : Fin 17 => k.val) e
      change j.val = 15 at hn
      have := j.isLt
      omega
    change V (l (Fin.castLEEmb (by decide : 13 ≤ 17) j)) = []
    simp only [V, U, update_of_ne (ne j0), update_of_ne (ne j15)]
    exact he _ j0
  have hNames := formulaCompactNames_run q V (prepareFormula φ) (1200 * N) hv0
    (by rw [hv0]; exact hLen) hvWork
  have hOut : update V (l 0) [] = setTwo S (l 0) (l 15) [] w := by
    dsimp only [V, U, setTwo]
    rw [update_comm (ne (show (15 : Fin 17) ≠ 0 by decide)), update_idem]
  change Works (formulaCompactNames q) _ V (some ((), setTwo (update V (l 0) [])
    (l 11) (l 12) (bitEncode (formulaNameList (prepareFormula φ)))
      (bitEncode (occurringVars (prepareFormula φ))))) at hNames
  rw [hOut] at hNames
  have hTail := bind_some (q := fun _ => formulaCompactNames q) hCopy hNames
  have hMid := bind_some (q := fun _ => bind (copy (l 0) (l 15) (l 16))
    (fun _ => formulaCompactNames q)) hMove hTail
  have h := bind_some (q := fun _ => bind (move (l 3) (l 0)) fun _ =>
    bind (copy (l 0) (l 15) (l 16)) (fun _ => formulaCompactNames q)) hPrep hMid
  refine h.mono ?_
  dsimp only [prepareWithNamesBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
