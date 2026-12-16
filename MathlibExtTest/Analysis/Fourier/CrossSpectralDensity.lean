/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.CrossSpectralDensity

/-!
# Tests for the cross-spectral density matrix

The zero autocovariance sequence has zero cross-spectral density and zero coherency.
-/

namespace MathlibExtTest.Analysis.Fourier.CrossSpectralDensity

open MathlibExt.Analysis.Fourier.CrossSpectralDensity

example (d : ℕ) (ω : ℝ) :
    crossSpectralDensityMatrix (fun _ : ℤ => (0 : Matrix (Fin d) (Fin d) ℝ)) ω = 0 := by
  simp [crossSpectralDensityMatrix]

example (d : ℕ) (i j : Fin d) (ω : ℝ) :
    complexCoherency (fun _ : ℤ => (0 : Matrix (Fin d) (Fin d) ℝ)) i j ω = 0 := by
  simp [complexCoherency, crossSpectralDensityMatrix]

end MathlibExtTest.Analysis.Fourier.CrossSpectralDensity
