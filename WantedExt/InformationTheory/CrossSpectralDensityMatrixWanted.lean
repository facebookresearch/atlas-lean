/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

public section

open scoped Matrix.Norms.Elementwise

namespace InformationTheory

/-- The cross-spectral density matrix `S : ℝ → Matrix (Fin d) (Fin d) ℂ` of a
`d`-channel real-valued zero-mean weakly stationary time series with
autocovariance sequence `Γ : ℤ → Matrix (Fin d) (Fin d) ℝ` satisfying absolute
summability `Summable (fun h : ℤ => ‖Γ h‖)` where `‖·‖` is the elementwise sup norm,
lag-transpose symmetry `∀ h, Γ (-h) = (Γ h).transpose`, and nonnegative definiteness
(`0 ≤ ∑ r s i j, a r i * Γ (r - s) i j * a s j` for all `n` and `a`),
given by `S ω = ∑' h : ℤ, Complex.exp (-Complex.I * (ω : ℂ) * (h : ℂ)) • ((Γ h).map Complex.ofReal)`
for all `ω : ℝ`. It is continuous, `2π`-periodic (`Function.Periodic S (2 * Real.pi)`),
Hermitian (`(S ω).conjTranspose = S ω`) and conjugate-symmetric (`S (-ω)` is the entrywise
conjugate of `S ω`). At any `ω ∈ Set.Icc (-Real.pi) Real.pi` with `0 < (S ω i i).re` and
`0 < (S ω j j).re`, the complex coherency `C i j ω` is
`S ω i j / ↑(Real.sqrt ((S ω i i).re * (S ω j j).re))`.

Sources: D. R. Brillinger, _Time Series: Data Analysis and Theory_, Classics in Applied
Mathematics 36, SIAM, 2001, Section 2.5, https://doi.org/10.1137/1.9780898719246;
P. J. Brockwell and R. A. Davis, _Time Series: Theory and Methods_, 2nd ed., Springer,
1991, Section 11.6, https://doi.org/10.1007/978-1-4419-0320-4. -/
def_wanted crossSpectralDensityMatrix (d : ℕ)
    (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hΓsumm : Summable (fun h : ℤ => ‖Γ h‖))
    (hΓsymm : ∀ h : ℤ, Γ (-h) = (Γ h).transpose)
    (hΓnndef : ∀ (n : ℕ) (a : Fin n → Fin d → ℝ),
      0 ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        a r i * Γ ((r : ℤ) - (s : ℤ)) i j * a s j) :
    { p : (ℝ → Matrix (Fin d) (Fin d) ℂ) × (Fin d → Fin d → ℝ → ℂ) //
      (∀ ω : ℝ, p.1 ω = ∑' h : ℤ, Complex.exp (-Complex.I * (ω : ℂ) * (h : ℂ)) •
        ((Γ h).map Complex.ofReal)) ∧
      Continuous p.1 ∧
      Function.Periodic p.1 (2 * Real.pi) ∧
      (∀ ω : ℝ, (p.1 ω).conjTranspose = p.1 ω) ∧
      (∀ ω : ℝ, p.1 (-ω) = (p.1 ω).map (starRingEnd ℂ)) ∧
      (∀ i j ω, ω ∈ Set.Icc (-Real.pi) Real.pi → 0 < (p.1 ω i i).re → 0 < (p.1 ω j j).re →
        p.2 i j ω = p.1 ω i j / ((Real.sqrt ((p.1 ω i i).re * (p.1 ω j j).re) : ℝ) : ℂ)) }

end InformationTheory
