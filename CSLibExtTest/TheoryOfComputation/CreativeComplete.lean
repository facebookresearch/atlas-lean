/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.TheoryOfComputation.CreativeComplete
import CSLibExt.Computability.Decidability.REComplete

open Cslib.CreativeCompleteWanted Cslib.Decidability Cslib.MyhillCreativeWanted

-- In particular, one can reduce a noncomputable RE set, not just decidable sets.
example {P : ℕ → Prop} (hP : Creative P) : ManyOneReducible haltingSet P :=
  creative_complete hP rePred_haltingSet

-- A concrete creative target: a total productive witness for the complement of the halting
-- set also satisfies the partial-witness definition.
example {Q : ℕ → Prop} (hQ : REPred Q) : ManyOneReducible Q haltingSet := by
  obtain ⟨q, hq, hp⟩ := (myhill_creative rePred_haltingSet).1.mpr (oneOneEquiv_refl haltingSet)
  apply creative_complete (Q := Q) _ hQ
  exact ⟨rePred_haltingSet, fun e => Part.some (q e), hq.partrec,
    fun e he => ⟨trivial, hp e he⟩⟩
