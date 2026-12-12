/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SpectralConcentrationMatrix

@[expose] public section

open InformationTheory

namespace MathlibExtTest.InformationTheory.SpectralConcentrationMatrix

/-- In the `1 × 1` case the matrix is the single entry `2W`. -/
example (W : ℝ) : spectralConcentrationMatrix 1 W 0 0 = 2 * W := by
  simp [spectralConcentrationMatrix]

/-- Every diagonal entry is `2W`. -/
example (N : ℕ) (W : ℝ) (i : Fin N) : spectralConcentrationMatrix N W i i = 2 * W := by
  simp [spectralConcentrationMatrix]

end MathlibExtTest.InformationTheory.SpectralConcentrationMatrix
