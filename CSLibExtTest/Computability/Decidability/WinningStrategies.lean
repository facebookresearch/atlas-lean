/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.WinningStrategies

namespace Cslib.Decidability

open MathlibExt.SetTheory.Determinacy
open Nat.Partrec (Code)

-- With the even numbers as the enumerated set, B can force an odd sum.
private def evenRule (p : ℕ × ℕ × ℕ) : Bool := !decide (p.1 + p.2.1 = 2 * p.2.2)

example : evenRule (2, 4, 3) = false ∧ evenRule (2, 3, 3) = true := by decide

example : ∀ x z, evenRule (x, x + 1, z) = true := by
  intro x z
  simp only [evenRule, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

-- In a two-move game won by B exactly when its move is twice A's move, this pair of
-- strategies makes the first move 3 and the reply 6; subsequent moves do not enter the payoff.
example :
    let a : List ℕ → ℕ := fun _ ↦ 3
    let b : List ℕ → ℕ := fun l ↦ 2 * l.headD 0
    let W : (Fin 2 → ℕ) → Bool := fun moves ↦ decide (moves 1 = 2 * moves 0)
    W (fun i ↦ play a b i) = true := by
  intro a b W
  have ha : play a b 0 = 3 := by rw [play_eq]; rfl
  have hlen := length_history (play a b) 1
  have hfirst := getElem?_history (x := play a b) (show 0 < 1 by decide)
  have hhist : history (play a b) 1 = [3] := by
    generalize history (play a b) 1 = l at hlen hfirst ⊢
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      have hx : x = 3 := by simpa [ha] using hfirst
      have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      simp [hx, hxs]
  have hb : play a b 1 = 6 := by rw [play_eq, hhist]; rfl
  change decide (play a b 1 = 2 * play a b 0) = true
  rw [ha, hb]
  decide

-- A single move can be a successful simulation bound for a halting code, but no move
-- is a successful bound for a program searching for a zero in the constant sequence 1.
example : (Code.evaln 1 Code.zero 0).isSome = true := by
  simp [Code.evaln.eq_2]

private def diverges : Code := Code.rfind' (Code.const 1)

example (x : ℕ) : (Code.evaln x diverges 0).isSome = false := by
  cases he : Code.evaln x diverges 0 with
  | none => rfl
  | some n =>
    have hn : n ∈ diverges.eval 0 := Code.evaln_sound he
    have hsearch : ¬ (Nat.rfind (fun _ ↦ Part.some false : ℕ →. Bool)).Dom := by
      intro h
      obtain ⟨_, hk, _⟩ := Nat.rfind_dom.mp h
      exact (by decide : true ≠ false) (Part.mem_some_iff.mp hk)
    have h : ¬ (diverges.eval 0).Dom := by
      simpa [diverges, Code.eval, Nat.unpaired] using hsearch
    exact (h (Part.dom_iff_mem.mpr ⟨n, hn⟩)).elim

-- Client: on the existential winning game, every computable reply loses on some play.
example : ∃ W : ℕ × ℕ × ℕ → Bool, Computable W ∧
    (∃ w : ℕ → ℕ, ∀ x z, W (x, w x, z) = true) ∧
    ∀ w : ℕ → ℕ, Computable w → ∃ x z, W (x, w x, z) = false := by
  classical
  obtain ⟨W, hW, hwin, hnot⟩ := exists_three_move_winning_not_computable.1
  refine ⟨W, hW, hwin, fun w hw ↦ ?_⟩
  by_contra! h
  exact hnot ⟨w, hw, fun x z ↦ Bool.eq_true_of_ne_false (h x z)⟩

end Cslib.Decidability
