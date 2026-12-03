/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.FiniteComputableGame

/-! # Tests for finite games with computable winning functions -/

set_option autoImplicit false

namespace MathlibExt.GameTheory

open MathlibExt.SetTheory.Determinacy

-- Player I wins exactly when their first move is 1.
private def oneMove : FiniteComputableGame where
  moves := 1
  moves_pos := by decide
  winner x := decide (x 0 = 1)
  winner_computable :=
    (Primrec.eq.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1)))
      (Primrec.const (1 : ℕ))).decide.to_comp

example : (fun _ ↦ 1) ∈ oneMove.payoff := rfl

example : (fun _ ↦ 0) ∉ oneMove.payoff := by
  change ¬ decide ((0 : ℕ) = 1) = true
  decide

-- The play changes after the first move, but its winner does not change.
example : (fun n ↦ if n = 0 then 1 else 7) ∈ oneMove.payoff := rfl

example : oneMove.FirstWins := by
  refine ⟨fun _ ↦ 1, fun s hs ↦ ?_⟩
  have h : s 0 = 1 := hs 0 (by decide) (by decide)
  change decide (s 0 = 1) = true
  simp [h]

-- Player II wins exactly when they copy the first move.
private def copyGame : FiniteComputableGame where
  moves := 2
  moves_pos := by decide
  winner x := !decide (x 1 = x 0)
  winner_computable :=
    (Primrec.not.comp ((Primrec.eq.comp
      (Primrec.fin_app.comp Primrec.id (Primrec.const (1 : Fin 2)))
      (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 2)))).decide)).to_comp

example : copyGame.SecondWins := by
  refine ⟨fun l ↦ l.headD 0, fun s hs ↦ ?_⟩
  have h : s 1 = s 0 := by
    simpa [history, List.ofFn_succ] using hs 1 (by decide) (by decide)
  change ¬ (!decide (s 1 = s 0)) = true
  simp [h]

end MathlibExt.GameTheory
