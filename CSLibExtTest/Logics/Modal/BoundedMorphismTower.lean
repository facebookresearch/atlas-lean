/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismTower

namespace Cslib.Modal

private abbrev World := Bool × List Bool

private def model : KripkeModel World Bool where
  nonempty_world := ⟨(false, [])⟩
  rel x y := y.1 = !x.1
  valuation x atom := x.1 = atom

-- The bonding map forgets one list entry and preserves the toggling edge.
private def down : BoundedMorphism model model where
  toFun x := (x.1, x.2.tail)
  atom_iff _ _ := Iff.rfl
  forth := fun edge ↦ edge
  back := by
    intro x y edge
    exact ⟨(y.1, true :: y.2), edge, by cases y; rfl⟩

private def tower : BoundedMorphismTower Bool where
  World _ := World
  model _ := model
  bonding _ := down

private theorem onto (n : Nat) : Function.Surjective (tower.bonding n) :=
  fun x ↦ ⟨(x.1, true :: x.2), by cases x; rfl⟩

-- Prescribing a nonzero-level coordinate determines its image one level down.
example : ∃ x : tower.Thread,
    tower.projection onto 2 x = (false, [true, false]) ∧
    tower.projection onto 1 x = (false, [false]) := by
  obtain ⟨x, found⟩ := tower.projection_surjective onto 2 (false, [true, false])
  refine ⟨x, found, ?_⟩
  have h := congrArg (fun m : BoundedMorphism (tower.threadModel onto) (tower.model 1) ↦ m x)
    (tower.bonding_comp_projection onto 1)
  rw [BoundedMorphism.comp_apply, found] at h
  exact h.symm

-- The lifted thread follows an edge at every level, not just at the prescribed one.
example (x : tower.Thread) : ∃ y : tower.Thread,
    (∀ n, (y.atLevel n).1 = !(x.atLevel n).1) ∧
    tower.projection onto 2 y = (!(x.atLevel 2).1, [true]) := by
  obtain ⟨y, edge, projected⟩ := (tower.projection onto 2).back
    (show (tower.model 2).rel (tower.projection onto 2 x)
      (!(x.atLevel 2).1, [true]) by rw [BoundedMorphismTower.projection_apply]; rfl)
  exact ⟨y, (tower.threadModel_rel_iff onto x y).mp edge, projected⟩

end Cslib.Modal
