/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.NoncrossingPartition.ChordSplit
import Mathlib.Tactic.IntervalCases

/-! Original offset labels survive both parts of an outer chord. -/

namespace NoncrossingPartition.TestsChordSplit

private theorem emptyMatch : IsNCMatching 0 id :=
  ⟨by simp,by simp,by simp,by intro a b lo hi; change b < a at hi; omega,by simp⟩
private def pair := glue 0 0 id id
example : IsNCMatching 2 pair := isNCMatching_glue emptyMatch emptyMatch rfl
example : chords 4 (glue 2 0 pair id) = [(0,3),(1,2)] := by decide
example : OnChords 9 4 (glue 2 0 pair id) (fun a b => a+b=21) := by
  refine (onChords_glue 9 2 0 pair id (fun a b => a+b=21)).mpr ?_
  refine ⟨rfl,?_,by simp [OnChords]⟩
  intro i m h; interval_cases i <;> decide +revert

-- Forward-pair extraction alone does not validate partner bounds or coverage.
example : chords 2 (fun _ => 7) = [(0,7),(1,7)] := by decide +kernel

end NoncrossingPartition.TestsChordSplit
