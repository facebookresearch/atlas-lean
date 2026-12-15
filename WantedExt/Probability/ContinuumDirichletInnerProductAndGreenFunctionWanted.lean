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

open Filter InnerProductSpace MeasureTheory Set
open scoped Gradient Laplacian RealInnerProductSpace Topology

namespace WantedExt.Probability.ContinuumDirichletInnerProductAndGreenFunctionWanted

/- Data specifying the Dirichlet Hilbert-space completion and the correspondingly normalized
Dirichlet Green kernel of a planar domain. -/
@[nolint docBlame]
structure PlanarDirichletGreenData (D : TopologicalSpace.Opens ℂ) where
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
  green_bounded_away : ∀ (x : ℂ), x ∈ D → ∀ U : Set ℂ, U ∈ 𝓝 x →
    Bornology.IsBounded (green x '' ((D : Set ℂ) \ U))
  green_zero_boundary_quasiEverywhere : ∀ (x : ℂ), x ∈ D →
    ∃ Z : Set ℂ,
      Z ⊆ frontier (D : Set ℂ) ∧
        ¬WantedExt.Probability.WeightedLogarithmicEnergy.HasPositiveLogarithmicCapacity Z ∧
        ∀ ζ ∈ frontier (D : Set ℂ) \ Z,
          Tendsto (green x) (𝓝[(D : Set ℂ)] ζ) (𝓝 0)
  green_logarithmic_decomposition : ∀ (x : ℂ), x ∈ D →
    ∃ h : ℂ → ℝ,
      HarmonicOnNhd h D ∧
        ∀ y ∈ D, y ≠ x → green x y = -Real.log ‖x - y‖ + h y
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
`-(2π)⁻¹ Δρ` recovers every test function `ρ`. For each pole it is bounded outside every
neighbourhood of the pole and tends to zero along `D` at every boundary point except possibly
a set without positive logarithmic capacity. Away from the diagonal it is
`-log ‖x - y‖ + hₓ(y)`, where `hₓ` is harmonic on `D`. On the unit disk it is
`log ‖(1 - conj x * y) / (x - y)‖`.

The factor `(2π)⁻¹` is the normalization in which the logarithmic singularity has coefficient one;
it rescales the unnormalized Dirichlet form and the inverse of `-Δ` by reciprocal factors.

Sources: [B. Duplantier and S. Sheffield, *Liouville Quantum Gravity and KPZ*
(Introduction and §3.1)][duplantier2011lqg] for the scaled Dirichlet form, its Hilbert completion
and the correspondingly scaled Green kernel; [T. Ransford, *Potential Theory in the Complex
Plane* (Chapter 4, §4.4)][ransford1995potential] for the Greenian-domain characterization by
boundedness away from the pole and zero boundary limits outside a polar set;
[S. Sheffield, *Gaussian free fields for mathematicians* (§2.1)][sheffield2007gff] and
[N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*
(Chapter 1, Definition 1.11, Remark 1.12, Proposition 1.18, Theorem 1.23 and Definitions
1.39–1.40)][berestycki2024gff] for the unscaled Dirichlet form, completion and Green operator.
The Sheffield and Berestycki–Powell sources use the unscaled form. Berestycki–Powell's boundary
and decomposition results assume regular simply connected domains, and their equation (1.20)
gives the disk kernel only with pole `0`; those passages do not prove the general Greenian-domain
boundary clause or state the displayed all-poles disk formula. -/
public def_wanted planarDirichletInnerProductAndGreenFunction (D : TopologicalSpace.Opens ℂ)
    (hDconn : IsConnected (D : Set ℂ)) (hDproper : (D : Set ℂ) ≠ Set.univ)
    (hDgreen :
      WantedExt.Probability.WeightedLogarithmicEnergy.HasPositiveLogarithmicCapacity
        (D : Set ℂ)ᶜ) :
    PlanarDirichletGreenData D

end WantedExt.Probability.ContinuumDirichletInnerProductAndGreenFunctionWanted
