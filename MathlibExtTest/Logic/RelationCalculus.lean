/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.RelationCalculus

namespace RelationCalculusTest

open RelationCalculus

private def leftIdentity : Equation Unit := ⟨.comp .id (.letter ()), .letter ()⟩

example : Equation.Valid.{0, 0} leftIdentity := by
  intro X _ I
  exact SetRel.id_comp (I ())

example : Equation.FinitelyValid.{0, 0} leftIdentity := by
  apply Equation.Valid.finitelyValid
  intro X _ I
  exact SetRel.id_comp (I ())

private def assign (a : Bool) : SetRel Bool Bool :=
  if a then {(false, true)} else {(true, true)}

private def commute : Equation Bool :=
  ⟨.comp (.letter true) (.letter false), .comp (.letter false) (.letter true)⟩

-- The edge `false → true` has a successor in the first composition but not the second.
example : ¬ Equation.FinitelyValid.{0, 0} commute := by
  intro h
  have heq := h Bool ⟨false⟩ inferInstance assign
  have hp : (false, true) ∈ commute.lhs.eval assign := by
    change ∃ z : Bool, (false, z) ∈ assign true ∧ (z, true) ∈ assign false
    exact ⟨true, by simp [assign], by simp [assign]⟩
  change commute.lhs.eval assign = commute.rhs.eval assign at heq
  rw [heq] at hp
  change ∃ z : Bool, (false, z) ∈ assign false ∧ (z, true) ∈ assign true at hp
  obtain ⟨_, hw, _⟩ := hp
  simp [assign] at hw

example : (true, false) ∈ (Term.converse (.letter true)).eval assign := by
  simp [Term.eval, SetRel.inv, assign]

example : (Term.comp (.letter true) (.letter false)).UsesOnly {Operator.composition} := by
  simp [Term.UsesOnly]

example : ¬ (Term.comp (.letter true) (.compl (.letter false))).UsesOnly
    {Operator.composition} := by
  simp [Term.UsesOnly]

end RelationCalculusTest
