/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.HermitianPseudoInverse
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose

import MathlibExt.Analysis.Matrix.HermitianPseudoInverseUnique

/-!
# The Moore–Penrose inverse of a real symmetric matrix

The rectangular Penrose construction agrees with the spectral pseudoinverse on real symmetric
matrices.
-/

public section

namespace Matrix

/-- For a real symmetric square matrix, its Moore–Penrose inverse equals its spectral
pseudoinverse. -/
theorem IsSymm.moorePenrose_eq_spectralPseudoInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : moorePenrose A = spectralPseudoInverse A := by
  have hHerm := isHermitian_iff_isSymm.mpr hA
  obtain ⟨hAXA, hXAX, hAX, hXA⟩ := isMoorePenroseInverse_moorePenrose A
  exact eq_spectralPseudoInverse_of_penrose hHerm hAXA hXAX
    (isHermitian_iff_isSymm.mpr hAX) (isHermitian_iff_isSymm.mpr hXA)

end Matrix
