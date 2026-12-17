/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MSCGraphs

/-!
# Tests for MSC graphs

The examples paste a valid chart with itself, read the specifications of `mscGraphSemantics`, and
check that the chart with no events is valid.
-/

namespace CSLibExtTest.ComputerScience.MSCGraphs

open Cslib.MessageSequenceCharts

/-- Pasting two valid charts gives a valid chart, here a chart with itself. -/
example (P A : Type*) [Fintype P] (M : ChartData P A) (hM : M.Valid) : (M.paste M).Valid :=
  (mscGraphSemantics P A).paste_valid M M hM hM

/-- A word is in the language of an MSC graph exactly when it linearizes a chart of the graph. -/
example (P A : Type*) [Fintype P] (G : Graph P A) (w : List (Label P A)) :
    w ∈ (mscGraphSemantics P A).language G ↔
      ∃ (k : Nat) (path : Fin (k + 1) → G.Vertex), G.Accepting k path ∧
        w ∈ (G.pathChart k path).linearizations := by
  rw [(mscGraphSemantics P A).language_iff]
  constructor
  · rintro ⟨L, hL, hw⟩
    obtain ⟨k, path, hacc, rfl⟩ := ((mscGraphSemantics P A).mscLanguage_iff G L).1 hL
    exact ⟨k, path, hacc, hw⟩
  · rintro ⟨k, path, hacc, hw⟩
    exact ⟨_, ((mscGraphSemantics P A).mscLanguage_iff G _).2 ⟨k, path, hacc, rfl⟩, hw⟩

/-- The chart with no events. -/
def emptyChart (P A : Type*) [Inhabited P] : ChartData P A where
  Send := Empty
  Receive := Empty
  sendFintype := inferInstance
  receiveFintype := inferInstance
  matching := Equiv.refl Empty
  process := fun _ => default
  label := fun e => e.elim Empty.elim Empty.elim
  processLE := fun _ _ => True

/-- The chart with no events is valid, and so is its paste with itself. -/
example (P A : Type*) [Inhabited P] [Fintype P] :
    (emptyChart P A).Valid ∧ ((emptyChart P A).paste (emptyChart P A)).Valid := by
  have h : (emptyChart P A).Valid :=
    { labels := fun s => s.elim
      sameProcess := fun e => e.elim Empty.elim Empty.elim
      reflexive := fun _ => trivial
      transitive := fun _ _ _ _ _ => trivial
      antisymmetric := fun e => e.elim Empty.elim Empty.elim
      total := fun _ _ _ => Or.inl trivial
      partialOrder := ⟨{ le := fun _ _ => True
                         le_refl := fun _ => trivial
                         le_trans := fun _ _ _ _ _ => trivial
                         le_antisymm := fun e => e.elim Empty.elim Empty.elim },
        fun e => e.elim Empty.elim Empty.elim⟩
      fifo := fun s => s.elim }
  exact ⟨h, (mscGraphSemantics P A).paste_valid _ _ h h⟩

end CSLibExtTest.ComputerScience.MSCGraphs
