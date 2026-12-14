/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Probability.WeightedLogarithmicEnergyWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public noncomputable section

open InnerProductSpace MeasureTheory Set
open scoped Gradient Laplacian RealInnerProductSpace

namespace WantedExt.Probability.ContinuumDirichletInnerProductAndGreenFunctionWanted

/-- Data specifying the Dirichlet Hilbert-space completion and the correspondingly normalized
Dirichlet Green kernel of a planar domain. -/
structure PlanarDirichletGreenData (D : Opens ℂ) where
  H0One : Type
  [normedAddCommGroup : NormedAddCommGroup H0One]
  [normedSpace : NormedSpace ℝ H0One]
  [innerProductSpace : InnerProductSpace ℝ H0One]
  [completeSpace : CompleteSpace H0One]
  includeTest : TestFunction D ℝ ⊤ →ₗ[ℝ] H0One
  includeTest_injective : Function.Injective includeTest
  includeTest_dense : DenseRange includeTest
  includeTest_inner : ∀ f g : TestFunction D ℝ ⊤,
    inner ℝ (includeTest f) (includeTest g) =
      (1 / (2 * Real.pi)) *
        ∫ x in (D : Set ℂ),
          inner ℝ (gradient (f : ℂ → ℝ) x) (gradient (g : ℂ → ℝ) x)
  green : ℂ → ℂ → ℝ
  green_inverse : ∀ (ρ : TestFunction D ℝ ⊤) (x : ℂ), x ∈ D →
    ∫ y in (D : Set ℂ),
      green x y * (-(1 / (2 * Real.pi)) * Δ (ρ : ℂ → ℝ) y) = ρ x
  green_zero_boundary : ∀ (x : ℂ), x ∈ D → ∀ y ∈ frontier (D : Set ℂ), green x y = 0
  green_logarithmic_decomposition : ∀ (x : ℂ), x ∈ D →
    ∃ h : ℂ → ℝ,
      HarmonicOnNhd h D ∧
        (∀ y ∈ D, y ≠ x → green x y = -Real.log ‖x - y‖ + h y) ∧
        ∀ y ∈ frontier (D : Set ℂ), h y = Real.log ‖x - y‖
  green_unitDisk : (D : Set ℂ) = Metric.ball (0 : ℂ) 1 →
    ∀ (x : ℂ), x ∈ D → ∀ (y : ℂ), y ∈ D → x ≠ y →
      green x y = Real.log ‖(1 - starRingEnd ℂ x * y) / (x - y)‖

/-- **Planar Dirichlet inner product and Green's function.** Let `D` be a proper connected open
subset of `ℂ` whose complement has positive logarithmic capacity. The smooth compactly supported
real functions on `D`, with inner product
`(f, g) = (2π)⁻¹ ∫ x in D, ⟪gradient f x, gradient g x⟫_ℝ`, embed linearly, isometrically and
densely in a complete real inner-product space `H0One`, thereby specifying their Hilbert-space
completion `H₀¹(D)`.

The returned Green kernel is the integral kernel of `(-(2π)⁻¹ Δ)⁻¹`: applying it to
`-(2π)⁻¹ Δρ` recovers every test function `ρ`. It has zero boundary values and, away from the
diagonal, is `-log ‖x - y‖ + hₓ(y)`, where `hₓ` is harmonic on `D` and equals
`log ‖x - y‖` on the boundary. On the unit disk it is
`log ‖(1 - conj x * y) / (x - y)‖`.

The factor `(2π)⁻¹` is the normalization in which the logarithmic singularity has coefficient one;
it rescales the unnormalized Dirichlet form and the inverse of `-Δ` by reciprocal factors.

Sources: [S. Sheffield, *Gaussian free fields for mathematicians* (§2.1)][sheffield2007gff];
[N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*
(Chapter 1, Definition 1.11, Remark 1.12, Proposition 1.18, Theorem 1.23 and Definitions
1.39–1.40)][berestycki2024gff]. -/
public def_wanted planarDirichletInnerProductAndGreenFunction (D : Opens ℂ)
    (hDconn : IsConnected (D : Set ℂ)) (hDproper : (D : Set ℂ) ≠ Set.univ)
    (hDgreen :
      WantedExt.Probability.WeightedLogarithmicEnergy.HasPositiveLogarithmicCapacity
        (D : Set ℂ)ᶜ) :
    PlanarDirichletGreenData D

end WantedExt.Probability.ContinuumDirichletInnerProductAndGreenFunctionWanted
