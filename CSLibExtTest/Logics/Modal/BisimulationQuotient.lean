/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.BisimulationQuotient

open Cslib.Modal

private def toggle : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun w v => v = !w, fun _ _ => True⟩

private def sameClass : Setoid Bool where
  r _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

private theorem toggleBisimulation : Bisimulation toggle toggle sameClass.r where
  atom_iff _ _ := Iff.rfl
  forth {_ v _} _ _ := ⟨!v, rfl, trivial⟩
  back {w _ _} _ _ := ⟨!w, rfl, trivial⟩

-- The original two-cycle has no literal loop at false.
example : ¬ toggle.rel false false := fun h => Bool.noConfusion h

-- The edge from false to true becomes a self-loop on their common quotient class.
example : (toggle.bisimulationQuotient sameClass toggleBisimulation).rel
    (Quotient.mk sameClass false) (Quotient.mk sameClass false) :=
  ⟨false, true, rfl, @Quotient.sound Bool sameClass true false trivial, rfl⟩

-- The diamond witness survives in the quotient even though the worlds are identified.
example : (toggle.bisimulationQuotient sameClass toggleBisimulation).Satisfies
    (Quotient.mk sameClass false) (Formula.atom ()).dia :=
  (toggle.bisimulationQuotient_satisfies_iff sameClass toggleBisimulation false _).mp
    ((toggle.satisfies_dia false _).mpr ⟨true, rfl, trivial⟩)
