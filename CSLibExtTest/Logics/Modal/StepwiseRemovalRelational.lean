/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StepwiseRemovalRelational

/-! # Relational stepwise-removal examples -/

open Cslib.Modal.StepwiseRemoval Cslib.Logic.StepwiseRemovalWanted

namespace StepwiseRemovalRelationalTest

private def two : RelModel Bool Bool Unit where
  nonempty_world := ⟨false⟩
  rel i s t := i = true ∧ s = false ∧ t = true
  valuation s _ := s = true

private abbrev sem := mlsrSemantics Unit

-- Only the true-indexed diamond reaches the world that satisfies the atom.
example : sem.satisfies two false (.dia true (.atom ())) ∧
    ¬ sem.satisfies two false (.dia false (.atom ())) := by
  constructor
  · exact (sem.satisfies_dia two false true _).2
      ⟨true, ⟨rfl, rfl, rfl⟩, (sem.satisfies_atom two true ()).2 rfl⟩
  · intro h
    obtain ⟨_, hr, _⟩ := (sem.satisfies_dia two false false _).1 h
    exact Bool.noConfusion hr.1

-- The atom is tested at true before the deletion. Afterwards its world is not reachable.
private theorem removal_holds :
    sem.satisfies two false (.remove (.atom ()) (.neg (.dia true (.atom ())))) := by
  let hne : true ≠ false := by decide
  apply (sem.satisfies_remove two false _ _).2
  refine ⟨true, hne, (sem.satisfies_atom two true ()).2 rfl, ?_⟩
  let cut := two.deletePoint true false hne
  apply (sem.satisfies_neg cut _ _).2
  intro h
  obtain ⟨t, hr, _⟩ := (sem.satisfies_dia cut _ true _).1 h
  exact t.property hr.2.2

example : sem.satisfiable (.remove (.atom ()) (.neg (.dia true (.atom ())))) :=
  (sem.satisfiable_spec _).2 ⟨Bool, two, false, removal_holds⟩

-- A second cut cannot delete the focal point or reuse the already deleted point.
example : ¬ sem.satisfies two false (.remove (.atom ()) (.remove .top .top)) := by
  intro h
  obtain ⟨t, hne, ht, hs⟩ := (sem.satisfies_remove two false _ _).1 h
  have ht' : t = true := (sem.satisfies_atom two t ()).1 ht
  subst t
  let cut := two.deletePoint true false hne
  obtain ⟨x, hx, _, _⟩ := (sem.satisfies_remove cut _ .top .top).1 hs
  apply hx
  apply Subtype.ext
  cases hv : x.val with
  | false => rfl
  | true => exact (x.property hv).elim

-- The object-language embedding is valid at a specified index, not just at Unit's index.
example (M : Cslib.Modal.KripkeModel Bool Unit) (s i : Bool) (φ : Cslib.Modal.Formula Unit) :
    sem.satisfies (RelModel.ofKripke M) s (Formula.ofBasicAt i φ) ↔ M.Satisfies s φ :=
  sem.basic_agrees i M s φ

end StepwiseRemovalRelationalTest
