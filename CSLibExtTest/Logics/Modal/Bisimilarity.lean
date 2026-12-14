/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.Bisimilarity

open Cslib.Modal Cslib.Modal.Bisimulation

private def oneLoop : KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

private def twoCycle : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun w v => v = !w, fun _ _ => True⟩

private def ray : KripkeModel Nat Unit :=
  ⟨⟨0⟩, fun w v => v = w + 1, fun _ _ => True⟩

private theorem oneLoopToCycle : Bisimulation oneLoop twoCycle (fun _ _ => True) where
  atom_iff _ _ := Iff.rfl
  forth {_ v _} _ _ := ⟨!v, rfl, trivial⟩
  back _ _ := ⟨(), trivial, trivial⟩

private theorem cycleToRay : Bisimulation twoCycle ray (fun _ _ => True) where
  atom_iff _ _ := Iff.rfl
  forth {_ n _} _ _ := ⟨n + 1, rfl, trivial⟩
  back {v _ _} _ _ := ⟨!v, rfl, trivial⟩

-- A self-loop and a ray are bisimilar via a two-cycle, despite different world types.
example (n : Nat) : Bisimilar oneLoop ray () n :=
  (oneLoopToCycle.to_bisimilar (v := false) trivial).trans (cycleToRay.to_bisimilar trivial)

example (n : Nat) : Bisimilar ray oneLoop n () :=
  ((oneLoopToCycle.to_bisimilar (v := true) trivial).trans
    (cycleToRay.to_bisimilar (v := n) trivial)).symm

private def dead : KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ => False, fun _ _ => True⟩

-- Agreeing on atoms is not enough: the largest bisimulation still has to match successors.
example : ¬ Bisimilar oneLoop dead () () := by
  intro h
  have edge : oneLoop.rel () () := trivial
  obtain ⟨_, impossible, _⟩ := (Bisimilar.isBisimulation oneLoop dead).forth h edge
  exact impossible
