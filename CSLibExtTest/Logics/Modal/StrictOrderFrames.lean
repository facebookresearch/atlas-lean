/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StrictOrderFrames

open Cslib.Modal Cslib.Modal.ElementaryFrames

private def oneEdge : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun x y => x = false ∧ y = true, fun _ _ => True⟩

private abbrev p : Formula Unit := .atom ()

-- A finite strict frame may satisfy the first diamond at a world.
example : oneEdge.Satisfies false p.dia :=
  (oneEdge.satisfies_dia false p).mpr ⟨true, ⟨rfl, rfl⟩, trivial⟩

-- The box of the diamond rules that out once both conditions are required.
example : ¬ oneEdge.Satisfies false (p.dia.and (.box p.dia)) := by
  apply not_satisfies_dia_and_box_dia_of_finite
  · constructor
    intro x hx
    exact Bool.noConfusion (hx.1.symm.trans hx.2)
  · constructor
    intro _ _ _ hxy hyz
    exact ⟨hxy.1, hyz.2⟩

example : FrameModels oneEdge strictFrameSentence := by
  apply (frameModels_strictFrameSentence_iff oneEdge).mpr
  refine ⟨?_, ?_⟩
  · constructor
    intro x hx
    exact Bool.noConfusion (hx.1.symm.trans hx.2)
  · constructor
    intro _ _ _ hxy hyz
    exact ⟨hxy.1, hyz.2⟩

example : GlobalSatisfiable strictFrameSentence (p.dia.and (.box p.dia)) ∧
    ¬ FiniteGlobalSatisfiable strictFrameSentence (p.dia.and (.box p.dia)) :=
  ⟨globalSatisfiable_dia_and_box_dia, not_finiteGlobalSatisfiable_dia_and_box_dia p⟩
