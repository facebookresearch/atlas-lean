/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.SpectralExpanding
import all Domains.Biology.ComputationalBiology.SpectralExpandingRecovery

/-! # Tests for converting pairwise ring observations to sparse input -/

namespace Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

open Cslib.Algorithms.Lean.SpectralExpanding

-- A radius-one ring on four vertices does not include diagonals. All actual graph edges other
-- than {0,1} are unsampled. The two additional observations must not replace the first sample.
private def oneMeasuredEdge : (ringGraph 4 1).edgeSet → SampleList Bool := fun e =>
  ⟨if e.val = s((0 : Fin 4), 1) then [true, false, true] else []⟩

example : ((ringObservations 4 1 oneMeasuredEdge).map fun e =>
    (e.lower.val, e.upper.val, e.first, e.rest)) = [(0, 1, true, [false, true])] := by decide

example : sampleCount (ringObservations 4 1 oneMeasuredEdge) = 3 := by
  unfold sampleCount
  decide +kernel

example : (ringObservations 4 1 (fun _ => ⟨[]⟩)).length = 0 := by decide

end Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
