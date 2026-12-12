/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# The spectral-concentration matrix

The real symmetric Toeplitz sinc matrix whose eigenvectors are Slepian's discrete prolate
spheroidal sequences.

## References

* D. Slepian, *Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The
  discrete case*, Bell System Technical Journal 57(5) (1978), Section 2.2, Equation (18),
  p. 1376.
-/

@[expose] public section

namespace InformationTheory

/-- **The spectral-concentration matrix.** For a sample length `N` and a half-bandwidth `W`,
the real `N × N` matrix with entries `2W` on the diagonal, `sin(2πW(m-n))/(π(m-n))` off it,
for `m n : Fin N`, where `m - n` is taken in `ℝ`. -/
noncomputable def spectralConcentrationMatrix (N : ℕ) (W : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m n => if m = n then 2 * W else
    Real.sin (2 * Real.pi * W * ((m.val : ℝ) - (n.val : ℝ))) /
      (Real.pi * ((m.val : ℝ) - (n.val : ℝ)))

end InformationTheory
