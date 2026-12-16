/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Real.Sqrt

/-!
# Cross-spectral density matrix and complex coherency

The matrix Fourier series of a matrix-valued autocovariance sequence, and the coherency obtained
by normalizing its entries by the auto-spectra.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.CrossSpectralDensity

/-- **Cross-spectral density matrix.** For a sequence `Γ : ℤ → Matrix (Fin d) (Fin d) ℝ` (the
autocovariance sequence of a `d`-channel series), the complex matrix
`S ω = ∑' h : ℤ, exp (-i ω h) • Γ h` at the frequency `ω : ℝ`, with the entries of `Γ h` read as
complex numbers and `∑'` the unconditional sum, which is `0` when the family is not summable. -/
noncomputable def crossSpectralDensityMatrix {d : ℕ} (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (ω : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑' h : ℤ, Complex.exp (-Complex.I * (ω : ℂ) * (h : ℂ)) • ((Γ h).map Complex.ofReal)

/-- **Complex coherency.** For channels `i` and `j` at the frequency `ω`, the entry
`S ω i j` of the cross-spectral density matrix `S = crossSpectralDensityMatrix Γ` divided by
`√(re (S ω i i) · re (S ω j j))`, the square root taken in `ℝ` (it is `0` for a negative
argument) and division by `0` giving `0`. -/
noncomputable def complexCoherency {d : ℕ} (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (ω : ℝ) : ℂ :=
  crossSpectralDensityMatrix Γ ω i j /
    ((Real.sqrt ((crossSpectralDensityMatrix Γ ω i i).re *
      (crossSpectralDensityMatrix Γ ω j j).re) : ℝ) : ℂ)

end MathlibExt.Analysis.Fourier.CrossSpectralDensity
