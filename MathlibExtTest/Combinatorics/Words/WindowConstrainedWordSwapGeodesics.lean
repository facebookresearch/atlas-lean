/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.WindowConstrainedWordSwapGeodesics
public meta import MathlibExt.Combinatorics.Words.WindowConstrainedWordSwapGeodesics

import Mathlib.Tactic
open WindowSwap Equiv

example : Script (fun _ _ : Fin 2 => True) (swap 0 1) 1 := by
  apply Script.step 0 1 (by decide) (by simp)
  simpa using (Script.done (menu:=fun _ _ : Fin 2 => True) (by simp))

private def cycle3 : Perm (Fin 3) := swap 0 1 * swap 1 2
private def holes (t s : Fin 3) := t=s ∨ t=cycle3 s
private theorem begins {I : Type*} [DecidableEq I] {m : I → I → Prop} {p : Perm I} {k : ℕ}
    (s : Script m p k) : ∀ x, m (p x) x := by cases s <;> assumption
private theorem starts {I : Type*} [DecidableEq I] {m : I → I → Prop} {p : Perm I} {k : ℕ}
    (s : Script m p k) (ne : p≠1) : ∃ a b : I, a≠b ∧ ∀ x : I, m (((p*swap a b) : Perm I) x) x := by
  cases s with
  | done => exact False.elim (ne rfl)
  | step a b ab _ t => exact ⟨a,b,ab,begins t⟩

example (k : ℕ) : ¬Script holes cycle3 k := by
  intro s; obtain ⟨a,b,ne,ok⟩:=starts s (by decide : cycle3≠1)
  have none : ∀ a b : Fin 3, a≠b → ¬∀ x, holes ((cycle3*swap a b) x) x := by
    unfold holes; decide
  exact none _ _ ne ok
