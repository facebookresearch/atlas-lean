/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.SpectralExpanding
meta import CSLibExt.Algorithms.Lean.Graph.SpectralExpanding
meta import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic.NormNum

/-! # Tests for spectral observations, progressive votes, synchronous votes, and sparse work -/

namespace Cslib.Algorithms.Lean.SpectralExpanding

private def chain : List (ObservedEdge 4) :=
  [⟨0, 1, by decide, true, [false, false]⟩, ⟨1, 2, by decide, true, []⟩,
   ⟨2, 3, by decide, true, []⟩]

private def path : List (ObservedEdge 3) :=
  [⟨0, 1, by decide, true, []⟩, ⟨1, 2, by decide, true, []⟩]

private def tied : List (ObservedEdge 2) := [⟨0, 1, by decide, false, [true]⟩]

-- The spectral sign is determined by the first sample, not the three-sample majority.
example : sampleMatrix chain 0 1 = -1 ∧ sampleMatrix chain 1 0 = -1 ∧
    sampleMatrix chain 0 2 = 0 ∧ sampleMatrix chain 0 0 = 0 := by
  norm_num [sampleMatrix, chain, ObservedEdge.entry, ObservedEdge.firstWeight]

-- Each later vertex reads its already expanded neighbor, not its incoming placeholder value.
example : (voteStages 1 0 chain #v[false, true, true, true]).ret.toArray =
    #[false, false, true, false] := by decide

-- Updating in place instead of reading the old vector would change the middle output.
#guard (voteStages 3 1 path #v[false, false, false]).ret.toArray == #[true, true, true]

#guard (voteStages 3 2 path #v[false, false, false]).ret.toArray == #[false, false, false]

-- Equal counts vote zero even when the preceding labels were ones.
#guard (voteStages 2 1 tied #v[true, true]).ret.toArray == #[false, false]

-- Empty input still visits and initializes vertices. It has no nonzero votes to propagate.
#guard (voteStages 1 2 [] #v[true, true, true]).ret.toArray == #[false, false, false]
#guard (voteStages 1 2 [] #v[true, true, true]).time == 18

-- In the core the three path coordinates get (−x₁, −x₀−x₂, −x₁); vertex 3 is excluded.
example : (powerPass 3 chain #v[2, 3, 5, 7]).ret.toArray = #[-3, -7, -3, 0] ∧
    (powerPass 3 chain #v[2, 3, 5, 7]).time = 11 := by decide

-- The executor visits all five samples during preprocessing, then reuses the edge tallies.
example : sampleCount chain = 5 ∧
    (voteStages 1 1 chain #v[false, true, true, true]).time = 39 := by decide

-- Independently implement the source's one-vote-per-sample formula for a synchronous round.
-- Compare it to the tallied worker for every labelling of this four-vertex example.
private def directRound (labels : Vector Bool 4) : Vector Bool 4 :=
  Vector.ofFn fun i =>
    let raw := chain.flatMap fun e =>
      if i = e.lower then (e.first :: e.rest).map (fun b => xor b (labels.get e.upper))
      else if i = e.upper then (e.first :: e.rest).map (fun b => xor b (labels.get e.lower))
      else []
    decide (raw.length < 2 * (raw.filter id).length)

#guard (List.range 16).all fun m =>
  let labels : Vector Bool 4 := Vector.ofFn fun i => m.testBit i.val
  (voteStages 4 1 chain labels).ret.toArray == (directRound labels).toArray

-- A finite power run uses the signed product before the forward vote, not the supplied seed.
#guard (powerEstimate 3 1 0 chain #v[2, 3, 5, 7]).ret.toArray == #[false, false, false, true]
#guard (powerEstimate 3 1 0 chain #v[2, 3, 5, 7]).time == 35

end Cslib.Algorithms.Lean.SpectralExpanding
