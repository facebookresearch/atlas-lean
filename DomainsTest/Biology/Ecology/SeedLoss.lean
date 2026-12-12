/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.SeedLoss

/-! Tests for the seed-loss definitions: an empty patch loses no seed, the zero kernel has mean
dispersal distance zero, and the zero function is not a dispersal density because it does not
integrate to `1`. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.SeedLoss

open Domains.Biology.Ecology.SeedLoss
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

example (A : ℝ) (f : Rn 2 → ℝ) : seedLossProb ∅ A f = 0 := by
  simp [seedLossProb]

example : meanDispersalDist (fun _ : Rn 2 => 0) = 0 := by
  simp [meanDispersalDist]

example : ¬ IsDispersalDensity (fun _ : Rn 2 => (0 : ℝ)) := by
  simp [IsDispersalDensity]

end DomainsTest.Biology.Ecology.SeedLoss
