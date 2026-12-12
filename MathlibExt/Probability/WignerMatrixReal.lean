/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Normalised real Wigner matrices

The normalised real Wigner matrix `X_N(i, j) = Z_{min(i,j), max(i,j)} / √N` built from an
upper-triangular array of real random variables, as stated for Wigner's theorem by the moment method
and keeping that entry's namespace, so that statements of other results can use it from a proved
library.

Source: G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
(2.1.2).
-/

module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace MathlibExt.Probability.WignerMatrixMomentsWanted

/-- **Normalised real Wigner matrix** `X_N(i, j) = Z_{min(i,j), max(i,j)} / √N` built from the
upper-triangular array `Z : ℕ → ℕ → Ω → ℝ` (Anderson, Guionnet and Zeitouni, (2.1.2), where the
diagonal entries are called `Yᵢ / √N`). -/
noncomputable def wignerMatrixReal {Ω : Type*} (Z : ℕ → ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => Z (min (i : ℕ) j) (max (i : ℕ) j) ω / Real.sqrt N

end MathlibExt.Probability.WignerMatrixMomentsWanted
