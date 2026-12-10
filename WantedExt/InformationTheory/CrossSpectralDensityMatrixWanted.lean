/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.CrossSpectralDensity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

public section

open scoped Matrix.Norms.Elementwise
open MathlibExt.Analysis.Fourier.CrossSpectralDensity

namespace InformationTheory

/-- **Multivariate cross-spectral density matrix and complex coherency.** Let
`Γ : ℤ → Matrix (Fin d) (Fin d) ℝ` be the autocovariance sequence of a `d`-channel real-valued
zero-mean weakly stationary time series: absolutely summable,
`Summable (fun h : ℤ => ‖Γ h‖)` with `‖·‖` the elementwise sup norm, with lag-transpose symmetry
`∀ h, Γ (-h) = (Γ h).transpose`, and nonnegative definite
(`0 ≤ ∑ r s i j, a r i * Γ (r - s) i j * a s j` for all `n` and `a`). Then its cross-spectral
density matrix `S = crossSpectralDensityMatrix Γ` is continuous, `2π`-periodic
(`Function.Periodic S (2 * Real.pi)`), Hermitian (`(S ω).conjTranspose = S ω`) and
conjugate-symmetric (`S (-ω)` is the entrywise conjugate of `S ω`).

Sources: D. R. Brillinger, _Time Series: Data Analysis and Theory_, Classics in Applied
Mathematics 36, SIAM, 2001, Section 2.5, https://doi.org/10.1137/1.9780898719246;
P. J. Brockwell and R. A. Davis, _Time Series: Theory and Methods_, 2nd ed., Springer,
1991, Section 11.6, https://doi.org/10.1007/978-1-4419-0320-4. -/
theorem_wanted crossSpectralDensityMatrix_properties (d : ℕ)
    (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hΓsumm : Summable (fun h : ℤ => ‖Γ h‖))
    (hΓsymm : ∀ h : ℤ, Γ (-h) = (Γ h).transpose)
    (hΓnndef : ∀ (n : ℕ) (a : Fin n → Fin d → ℝ),
      0 ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        a r i * Γ ((r : ℤ) - (s : ℤ)) i j * a s j) :
    Continuous (crossSpectralDensityMatrix Γ) ∧
      Function.Periodic (crossSpectralDensityMatrix Γ) (2 * Real.pi) ∧
      (∀ ω : ℝ, (crossSpectralDensityMatrix Γ ω).conjTranspose = crossSpectralDensityMatrix Γ ω) ∧
      (∀ ω : ℝ, crossSpectralDensityMatrix Γ (-ω) =
        (crossSpectralDensityMatrix Γ ω).map (starRingEnd ℂ))

end InformationTheory
