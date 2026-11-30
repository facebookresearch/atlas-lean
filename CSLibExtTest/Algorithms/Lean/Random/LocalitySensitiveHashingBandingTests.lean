/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.Banding
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
/-!
# Tests for banding amplification of locality-sensitive families

Checks for the banding clauses.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open MeasureTheory ProbabilityTheory

#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.andHash
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.measure_andHash_collision
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_andHash
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.measurableSet_bandCandidate
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.toReal_measure_bandCandidate
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb_monotoneOn
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandingProb_strictMonoOn
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate_near
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.bandCandidate_far
#check @Cslib.Algorithms.Lean.LocalitySensitiveHashing.toReal_measure_bandCandidate_minHash
