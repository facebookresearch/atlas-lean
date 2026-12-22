/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.SLDSoundness

/-!
# Tests for the soundness of SLD resolution

The empty program has the empty set as a Herbrand model, so by soundness no ground atom has an
SLD refutation from it.
-/

open Cslib.LogicProgramming Cslib.LogicProgramming.SLD

namespace CSLibExtTest.Logic.SLDSoundness

example {L : FirstOrder.Language} [Nonempty L.Constants] (A : Atom L) (hA : A.vars = ∅)
    (d : List (Step L)) : ¬ Successful (∅ : Set (Clause L)) [A] d := by
  intro h
  have hm := (sld_soundness.{_, _, 0} L ∅).2 A hA ⟨d, h⟩
  have hmodel : IsModel (groundInstances (∅ : Set (Clause L))) ∅ := by
    rintro c ⟨cl, hcl, -⟩
    simp at hcl
  exact (Set.mem_sInter.mp hm) ∅ hmodel

end CSLibExtTest.Logic.SLDSoundness
