/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the LICENSE file in the root directory of
this source tree.
-/

module

import CSLibExt.Logics.Modal.DisjointSum

open Cslib.Modal

private def isolated : KripkeModel Unit Unit :=
  ⟨⟨()⟩, fun _ _ => False, fun _ _ => False⟩

private def loopTrue : KripkeModel Bool Unit :=
  ⟨⟨false⟩, fun a b => a = b, fun _ _ => True⟩

-- Left worlds acquire no successors, even though the right worlds have self-loops.
example : (isolated.disjointSum loopTrue).Satisfies (.inl ()) (.box .bot) :=
  (isolated.disjointSum_satisfies_inl loopTrue () _).mpr (fun _ h => h)

-- A diamond witness survives inclusion of the right component.
example : (isolated.disjointSum loopTrue).Satisfies (.inr true) (Formula.atom ()).dia :=
  (isolated.disjointSum_satisfies_inr loopTrue true _).mpr
    ((loopTrue.satisfies_dia true _).mpr ⟨true, rfl, trivial⟩)

-- The true valuation on the right is not enough for global truth in the sum.
example : ¬ (isolated.disjointSum loopTrue).Valid (.atom ()) := by
  intro h
  exact ((isolated.disjointSum_valid_iff loopTrue _).mp h).1 ()

-- Truth at every world of both components does give global truth in the sum.
example : (isolated.disjointSum loopTrue).Valid Formula.top :=
  (isolated.disjointSum_valid_iff loopTrue _).mpr
    ⟨isolated.satisfies_top, loopTrue.satisfies_top⟩
