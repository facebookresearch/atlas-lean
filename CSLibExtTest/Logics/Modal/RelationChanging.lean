/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.RelationChanging
meta import Mathlib.Init

namespace Cslib.Modal.RelationChanging

private def oneEdge : KripkeModel Bool Unit where
  nonempty_world := ⟨false⟩
  rel x y := x = false ∧ y = true
  valuation x _ := x = true

private def noEdges : KripkeModel Bool Unit := { oneEdge with rel := fun _ _ => False }
private def allEdges : KripkeModel Bool Unit := { oneEdge with rel := fun _ _ => True }
private def p : Formula Unit := .atom ()
private def top : Formula Unit := .neg .bot

-- The same deletion moves the local evaluator and does not move the global evaluator.
example : (Formula.dynamic .localStep .delete p).Satisfies oneEdge false := by
  exact ⟨true, ⟨rfl, rfl⟩, rfl⟩

example : ¬(Formula.dynamic .globalStep .delete p).Satisfies oneEdge false := by
  rintro ⟨_, _, _, h⟩
  change false = true at h
  cases h

-- A global deletion changes the relation read by the next ordinary diamond.
example : (Formula.dynamic .globalStep .delete (.neg (.dia top))).Satisfies oneEdge false := by
  refine ⟨false, true, ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨_, ⟨h, hn⟩, _⟩
  exact hn h

example : ¬(Formula.dynamic .localStep .delete top).Satisfies noEdges false := by
  rintro ⟨_, h, _⟩
  exact h

-- A local bridge can move across an edge absent from the original model.
example : (Formula.dynamic .localStep .add p).Satisfies noEdges false := by
  exact ⟨true, id, rfl⟩

-- A global bridge stays at false; its nested diamond can use the added edge to reach true.
example : (Formula.dynamic .globalStep .add (.dia p)).Satisfies noEdges false := by
  exact ⟨false, true, id, true, Or.inr ⟨rfl, rfl⟩, rfl⟩

example : ¬(Formula.dynamic .globalStep .add top).Satisfies allEdges false := by
  rintro ⟨_, _, h, _⟩
  exact h trivial

-- Local swap moves to the old target, then the ordinary diamond traverses the new reverse edge.
example : (Formula.dynamic .localStep .reverse (.dia (.neg p))).Satisfies oneEdge false := by
  exact ⟨true, ⟨rfl, rfl⟩, false, Or.inr ⟨rfl, rfl⟩, Bool.noConfusion⟩

-- From true, there was no outgoing edge; the global swap can still pick false → true.
example : (Formula.dynamic .globalStep .reverse (.dia (.neg p))).Satisfies oneEdge true := by
  exact ⟨false, true, ⟨rfl, rfl⟩, false, Or.inr ⟨rfl, rfl⟩, Bool.noConfusion⟩

example : ¬(Formula.dynamic .localStep .reverse top).Satisfies oneEdge true := by
  rintro ⟨_, ⟨h, _⟩, _⟩
  cases h

example : ¬(Edit.reverse.update oneEdge false true).rel false true := by
  simp [oneEdge]

-- The swap must add after deleting: a swapped self-loop is still accessible.
example : (Formula.dynamic .localStep .reverse (.dia p)).Satisfies allEdges true := by
  exact ⟨true, trivial, true, Or.inr ⟨rfl, rfl⟩, rfl⟩

example : (Formula.dynamic .localStep .delete p).UsesOnly (fun _ change => change = .delete) :=
  ⟨rfl, trivial⟩

example : ¬(Formula.dynamic .localStep .add p).UsesOnly (fun _ change => change = .delete) := by
  intro h
  cases h.1

example : ¬(Formula.ofBasic (.box (.atom ()))).Satisfies oneEdge false → False := by
  intro h
  apply h
  apply (Formula.satisfies_ofBasic _ _ _).2
  intro v hv
  exact hv.2

example : Formula.Satisfiable.{0, 0} (.dynamic .localStep .add p) :=
  ⟨Bool, noEdges, false, true, id, rfl⟩

end Cslib.Modal.RelationChanging
