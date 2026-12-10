/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CurrentFluctuationTheorem

/-!
# Tests of Schnakenberg networks

The current increment of a chord is `1` along its orientation, `-1` against it, and `0` on any other
jump; on the diagonal the tilted generator is minus the total exit rate.
-/

namespace DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem

open WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

example (M : SchnakenbergNetwork Ω ι) (l : ι) :
    M.increment l (M.chord l).1 (M.chord l).2 = 1 := by
  simp [SchnakenbergNetwork.increment]

example (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ) (ω : Ω) :
    M.tilted lam ω ω = -∑ ω'' ∈ Finset.univ.erase ω, M.W ω ω'' := by
  simp [SchnakenbergNetwork.tilted]

end DomainsTest.Biology.Biophysics.CurrentFluctuationTheorem
