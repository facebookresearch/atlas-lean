/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SuccessorLocalFixedPoint

open Cslib.Modal

private def noSelectedNext {W : Type*} (M : KripkeModel W Unit) (P : Set W) : Set W :=
  {x | ¬ ∃ y, M.rel x y ∧ y ∈ P}

private theorem noSelectedNextLocal {W : Type*} (M : KripkeModel W Unit) :
    M.SuccessorLocal (noSelectedNext M) := by
  intro x P Q agrees
  constructor
  · rintro absent ⟨y, edge, hy⟩
    exact absent ⟨y, edge, (agrees y edge).mpr hy⟩
  · rintro absent ⟨y, edge, hy⟩
    exact absent ⟨y, edge, (agrees y edge).mp hy⟩

private def oneEdge : KripkeModel Bool Unit where
  nonempty_world := ⟨false⟩
  rel x y := x = true ∧ y = false
  valuation _ _ := False

private theorem terminalAcc : Acc (fun y x => oneEdge.rel x y) false := by
  refine Acc.intro _ fun _ edge => ?_
  exact False.elim (Bool.noConfusion edge.1)

private theorem oneEdgeTerminates : WellFounded (fun y x => oneEdge.rel x y) := by
  constructor
  intro x
  cases x with
  | false => exact terminalAcc
  | true =>
    refine Acc.intro _ fun y edge => ?_
    have eq : y = false := edge.2
    exact eq.symm ▸ terminalAcc

-- On the edge true → false, the negative diamond selects only the terminal world.
example : ∃! P : Set Bool, noSelectedNext oneEdge P = P :=
  oneEdge.existsUnique_successorLocal_fixedPoint (noSelectedNextLocal oneEdge) oneEdgeTerminates

example (P : Set Bool) (fixed : noSelectedNext oneEdge P = P) : false ∈ P ∧ true ∉ P := by
  have term : false ∈ noSelectedNext oneEdge P := by
    rintro ⟨_, edge, _⟩
    exact Bool.noConfusion edge.1
  have terminal : false ∈ P := fixed ▸ term
  refine ⟨terminal, fun root => ?_⟩
  have notSelected : true ∈ noSelectedNext oneEdge P := fixed.symm ▸ root
  exact notSelected ⟨false, ⟨rfl, rfl⟩, terminal⟩

private def loopModel : KripkeModel Unit Unit where
  nonempty_world := ⟨()⟩
  rel _ _ := True
  valuation _ _ := False

-- The same successor-local rule now demands that the only world negate its own membership.
example : ¬ ∃ P : Set Unit, noSelectedNext loopModel P = P := by
  rintro ⟨P, fixed⟩
  have absent : () ∉ P := fun yes => by
    have no : () ∈ noSelectedNext loopModel P := fixed.symm ▸ yes
    exact no ⟨(), trivial, yes⟩
  have yes : () ∈ noSelectedNext loopModel P := fun ⟨y, _, hy⟩ => by
    cases y
    exact absent hy
  exact absent (fixed ▸ yes)
