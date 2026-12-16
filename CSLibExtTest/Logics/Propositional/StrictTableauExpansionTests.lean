/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.StrictTableauExpansion
import Mathlib.Data.Set.Finite.Basic

/-!
# Tests for the termination of strict tableau expansion

Every expansion of the initial chain of `{P ∧ Q}` eventually loses strictness if it never stops,
the initial chain of a single atom admits no step and is therefore maximal, and finite sets have
strict maximal tableaux.
-/

namespace CSLibExtTest.Logics.Propositional.StrictTableauExpansion

open Cslib.Logic.PL.Tableau

private abbrev P : Formula Bool := .atom false
private abbrev Q : Formula Bool := .atom true

private abbrev C : Calculus Bool := propositionalTableau Bool

-- An expansion of the initial chain of `{P ∧ Q}` that never stops reaches a tableau that is not
-- strict.
example (stages : ℕ → Tree Bool) (h0 : stages 0 = Tree.seed [P.and Q])
    (hstep : ∀ n, C.Step (stages n) (stages (n + 1))) : ∃ n, ¬ (stages n).Strict := by
  by_contra h
  push Not at h
  refine (strict_tableau_expansions_finite {P.and Q}).1 ⟨stages, ?_, hstep, h⟩
  rw [h0]
  exact ⟨[P.and Q], by simp, by simp, .refl⟩

-- No step applies to the initial chain of a single atom, so it is a strict maximal tableau.
example (a : Bool) : C.Maximal (Tree.seed [Formula.atom a]) := by
  refine (strict_tableau_expansions_finite {Formula.atom a}).2.1 _
    ⟨[.atom a], by simp, by simp, .refl⟩ (fun _ _ _ _ _ _ _ hp _ => by simp at hp) ?_
  rintro U ⟨p, F, r, -, ⟨q, -, i, -, hi⟩, hr, -⟩
  obtain rfl : F = .atom a := by
    rcases i with _ | i <;> simp at hi
    exact hi.symm
  rw [(propositionalTableau_rule_eq_none_iff _).mpr (.inl ⟨a, .inl rfl⟩)] at hr
  cases hr

-- Finite sets of formulas have strict maximal tableaux.
example : ∃ T, C.IsTableau {P.and Q, (P.or Q).neg} T ∧ T.Strict ∧ C.Maximal T :=
  (strict_tableau_expansions_finite _).2.2 ((Set.finite_singleton _).insert _)

example : ∃ T, C.IsTableau ∅ T ∧ T.Strict ∧ C.Maximal T :=
  (strict_tableau_expansions_finite _).2.2 Set.finite_empty

end CSLibExtTest.Logics.Propositional.StrictTableauExpansion
