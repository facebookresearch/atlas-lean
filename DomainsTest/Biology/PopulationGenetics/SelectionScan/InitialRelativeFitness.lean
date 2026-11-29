/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Biology.PopulationGenetics.SelectionScan.InitialRelativeFitness

open Domains.Biology.PopulationGenetics.SelectionScan.InitialRelativeFitness

-- The right threshold is strict. Adjacency is tested before dropping any observations.
example : firstDetectedPair [⟨0, 1/20⟩, ⟨2, 1/10⟩, ⟨5, 1/2⟩] = some (⟨2, 1/10⟩, ⟨5, 1/2⟩) := by
  norm_num [firstDetectedPair, List.find?]

example : estimate [⟨0, 1/20⟩, ⟨2, 0⟩, ⟨5, 1/2⟩] = none := by
  norm_num [estimate, firstDetectedPair, List.find?]

-- A qualifying fixation invalidates the estimate; a later valid pair is not substituted.
example : estimate [⟨0, 1/20⟩, ⟨1, 1⟩, ⟨2, 1/4⟩, ⟨3, 1/2⟩] = none := by
  norm_num [estimate, firstDetectedPair, List.find?, pairSlope, Set.mem_Ioo]

example : estimate [⟨2, 1/4⟩, ⟨2, 1/2⟩] = none := by
  norm_num [estimate, firstDetectedPair, List.find?, pairSlope]

example : estimate ([] : List Sample) = none ∧ estimate [⟨0, 1/2⟩] = none := by
  simp [estimate, firstDetectedPair]

-- A defined zero is distinct from absence. Sampling times need not be equally spaced.
example : estimate [⟨0, 1/4⟩, ⟨3, 1/4⟩, ⟨5, 1/2⟩] = some 0 := by
  norm_num [estimate, firstDetectedPair, List.find?, pairSlope, Set.mem_Ioo]

-- The later frequency is *lower* but still above a tenth: no upward crossing is required.
example : estimate [⟨1, 0⟩, ⟨2, 1/2⟩, ⟨5, 1/4⟩] = some (-(Real.log 3) / 3) := by
  norm_num [estimate, firstDetectedPair, List.find?, pairSlope, Set.mem_Ioo]
  simp [one_div]

example : estimate [⟨2, 1/4⟩, ⟨5, 1/2⟩] = some (Real.log 3 / 3) := by
  norm_num [estimate, firstDetectedPair, List.find?, pairSlope, Set.mem_Ioo]
  simp [one_div]
