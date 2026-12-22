/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BoundedMorphismBisimulation

open Cslib.Modal

private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩
private def cycle : KripkeModel Bool Unit := ⟨⟨false⟩, fun w v => v = !w, fun _ _ => True⟩
private def ray : KripkeModel Nat Unit := ⟨⟨0⟩, fun w v => v = w + 1, fun _ _ => True⟩

private theorem cycleGraph : Bisimulation cycle loop (fun _ v => () = v) where
  atom_iff _ _ := Iff.rfl
  forth _ _ := ⟨(), trivial, rfl⟩
  back {w _ v'} _ _ := ⟨!w, rfl, Unit.ext () v'⟩

private def collapseCycle : BoundedMorphism cycle loop :=
  BoundedMorphism.ofGraphBisimulation (fun _ => ()) cycleGraph

private def collapseRay : BoundedMorphism ray loop where
  toFun _ := ()
  atom_iff _ _ := Iff.rfl
  forth _ := trivial
  back {w v'} _ := ⟨w + 1, rfl, Unit.ext () v'⟩

-- Different source types can be related by the images in the same one-world model.
example (n : Nat) (φ : Formula Unit) : cycle.Satisfies false φ ↔ ray.Satisfies n φ :=
  (collapseCycle.equalImage_bisimulation collapseRay).satisfies_iff φ false n rfl

-- The noninjective collapse makes the two distinct cycle worlds bisimilar within the source.
example (φ : Formula Unit) : cycle.Satisfies false φ ↔ cycle.Satisfies true φ :=
  collapseCycle.kernel_bisimulation.satisfies_iff φ false true rfl

private def dead : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => False, fun _ _ => True⟩

-- Atom agreement is insufficient: the graph of the dead-end map cannot match the loop.
example : ¬ Bisimulation dead loop (fun _ v => () = v) := by
  intro h
  obtain ⟨_, impossible, _⟩ := h.back (w := ()) (v := ()) (v' := ()) rfl trivial
  exact impossible
