/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Logics.FirstOrder.TreeExploration
import Batteries.Tactic.Lint
import Mathlib.ModelTheory.Order

/-!
# Tests for tree exploration

The first offer below is the input. If the opponent gives a different reply, replaying
from the root with that earlier reply makes the second terminal implication true.
-/

open FirstOrder FirstOrder.Language Cslib.Logic.TreeExploration

namespace CSLibExtTest.TreeExploration

variable {L : Language}

private def game (L : Language) : Game L 1 :=
  let v := fun i : Fin 3 ↦ (Term.var (Sum.inr i) : L.Term (Empty ⊕ Fin 3))
  .round (.var 0) (.var 0) (.leaf ((v 1).bdEqual (v 0) ⟹ (v 2).bdEqual (v 0))
    (.imp (.of_isAtomic (.equal _ _)) (.of_isAtomic (.equal _ _))))

private def replay (L : Language) : Script L 1 (.cons (game L) .nil) :=
  .extend .here (.var 0) (.extend (.there .here) (.var 2) .done)

example {M : Type*} [L.Structure M] (le : L.Formula (Fin 2))
    (hr : ∀ x : M, le.Realize ![x, x]) (x : M) :
    (replay L).Wins le ![x] (![x], PUnit.unit) := by
  refine ⟨hr x, fun z hz ↦ ⟨hz, fun w _ ↦ ?_⟩⟩
  change (z = x → w = x) ∨ (x = x → z = x) ∨ False
  by_cases h : z = x
  · exact Or.inr (Or.inl (fun _ ↦ h))
  · exact Or.inl (fun hz ↦ (h hz).elim)

private local instance : Language.order.Structure Bool := orderStructure Bool

private def boolLe : Language.order.Formula (Fin 2) :=
  Relations.formula₂ (L := Language.order) orderRel.le (Term.var 0) (Term.var 1)

example : ¬ (Script.extend (s := .cons (game Language.order) .nil) .here
    (Term.var (0 : Fin 1)) .done).Wins boolLe ![true] (![true], PUnit.unit) := by
  intro h
  have hl : boolLe.Realize ![false, true] := by
    change false ≤ true
    decide
  have hh := h.2 false hl
  change (true = true → false = true) ∨ False at hh
  exact Bool.noConfusion (hh.resolve_right id rfl)

example {M : Type*} [L.Structure M] (le : L.Formula (Fin 2)) (x : M) :
    (Script.done : Script L 1 (.cons (.leaf ⊥ .falsum) .nil)).Wins le ![x] (![x], PUnit.unit) ↔
      False := by simp [Script.Wins, Nodes.won]

private def twoRounds (L : Language) : Game L 1 :=
  let v := fun i : Fin 5 ↦ (Term.var (Sum.inr i) : L.Term (Empty ⊕ Fin 5))
  .round (.var 0) (.var 0) (.round (.var 2) (.var 1)
    (.leaf ((v 3).bdEqual (v 2)) (.of_isAtomic (.equal _ _))))

example {M : Type*} [L.Structure M] (le : L.Formula (Fin 2))
    (hr : ∀ x : M, le.Realize ![x, x]) (x : M) :
    (Script.extend (s := .cons (twoRounds L) .nil) .here (Term.var (0 : Fin 1))
      (.extend .here (.var 2) .done)).Wins le ![x] (![x], PUnit.unit) := by
  refine ⟨hr x, fun z _ ↦ ⟨hr z, fun _ _ ↦ Or.inl ?_⟩⟩
  rfl

#lint only unusedArguments in CSLibExt.Logics.FirstOrder.TreeExploration

end CSLibExtTest.TreeExploration
