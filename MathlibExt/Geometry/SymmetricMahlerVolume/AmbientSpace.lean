/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The ambient space of the symmetric Mahler volume conjecture
-/

@[expose] public section

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- Euclidean `n`-space. -/
abbrev AmbientSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
