/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.WSkS.Predicates
import Mathlib.Data.Fin.VecNotation
import Batteries.Tactic.Lint

/-! # Tests for WSkS-definable predicates -/

namespace Cslib.Logic.WSkS

-- Two distinct directions distinguish a prefix from a suffix, without a prefix atom.
example : (Formula.prefixFromSuccessors 0 1 : Formula 2 2 0).Realize ![[0], [0, 1]] Fin.elim0 :=
  (Formula.realize_prefixFromSuccessors ..).2 ⟨[1], rfl⟩

example : ¬ (Formula.prefixFromSuccessors 0 1 : Formula 2 2 0).Realize ![[1], [0, 1]] Fin.elim0 := by
  rw [Formula.realize_prefixFromSuccessors]
  decide

-- With no directions, the finite predecessor test still relates the root to itself.
example : (Formula.prefixFromSuccessors 0 0 : Formula 0 1 0).Realize ![[]] Fin.elim0 :=
  (Formula.realize_prefixFromSuccessors ..).2 ⟨[], rfl⟩

-- A definition with two independent free set variables, not a closed true sentence.
example (k : ℕ) : WSkSDefinable {A : Fin 2 → Finset (Node k) | A 0 ⊆ A 1} := by
  refine ⟨Formula.subset 0 1, ?_⟩
  ext A
  exact (Formula.realize_subset ..).symm

example (k : ℕ) : WSkSDefinable {A : Fin 1 → Finset (Node k) | A 0 = ∅} := by
  refine ⟨Formula.emptySet 0, ?_⟩
  ext A
  exact (Formula.realize_emptySet ..).symm

example (k : ℕ) : WSkSDefinable {A : Fin 1 → Finset (Node k) | ∃ u, A 0 = {u}} := by
  refine ⟨Formula.singletonSet 0, ?_⟩
  ext A
  exact (Formula.realize_singletonSet ..).symm

example : ¬ (Formula.singletonSet 0 : Formula 2 0 1).Realize Fin.elim0 ![∅] := by
  simp

end Cslib.Logic.WSkS

#lint only unusedArguments in CSLibExt.Logics.WSkS.Predicates

#print axioms Cslib.Logic.WSkS.Formula.realize_impl
#print axioms Cslib.Logic.WSkS.Formula.realize_conjoin
#print axioms Cslib.Logic.WSkS.Formula.realize_subset
#print axioms Cslib.Logic.WSkS.Formula.realize_emptySet
#print axioms Cslib.Logic.WSkS.Formula.realize_singletonSet
#print axioms Cslib.Logic.WSkS.Formula.realize_predecessorClosed
#print axioms Cslib.Logic.WSkS.Formula.realize_prefixFromSuccessors
