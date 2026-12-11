/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.GeometricIntergapLengths

open WantedExt.Biology.GeometricIntergapLengthsWanted

-- The neutral histogram at length zero is its scale.
example (C : ℝ) (ρ : unitInterval) : neutralHistogram C ρ 0 = C := by
  simp [neutralHistogram]

-- The empty histogram has no ungapped mass and, by totalization, zero excess.
example : ungappedMass (fun _ => 0) = 0 := by
  simp [ungappedMass]

example (C : ℝ) (ρ : unitInterval) (ℓmin : ℕ) : intergapExcess (fun _ => 0) C ρ ℓmin = 0 := by
  simp [intergapExcess, ungappedMass]
