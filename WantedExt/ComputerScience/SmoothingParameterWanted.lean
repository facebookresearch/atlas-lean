/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.DiscreteGaussianWanted
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Cslib.Crypto.SmoothingParameter

set_option autoImplicit false

open InnerProductSpace MeasureTheory Module
open scoped ENNReal

/-- **Dual lattice.** For a `ℤ`-submodule `L` of a real inner-product space `E`, the dual
lattice `L^*` is Mathlib's `LinearMap.BilinForm.dualSubmodule` applied to `innerₗ E`:
vectors `y` with `innerₗ E y x ∈ (1 : Submodule ℤ ℝ)` for all `x ∈ L`. By
real-inner-product symmetry this is `⟪x, y⟫ ∈ ℤ` (as a real number). -/
noncomputable def dualLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

/-- **Smoothing parameter of a lattice.** For a full-rank lattice `L` in a
finite-dimensional real inner-product space and `ε : ℝ`, the smoothing parameter `η_ε(L)`
is the infimum of the widths `s > 0` with
`gaussianMass (1 / s) 0 (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε`, where
`dualLattice L` is the dual lattice. Here the mass is `gaussianMass (1 / s) 0` evaluated
on the nonzero points of the dual. The right side is `ENNReal.ofReal ε`, which is `0` for
`ε ≤ 0`; for `ε > 0` this is the usual `ρ_{1/s}(L^* ∖ {0}) ≤ ε`. Discreteness and full
rank are expressed by `DiscreteTopology L` and `IsZLattice ℝ L`.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on
Gaussian Measures", SIAM Journal on Computing 37(1), 2007. -/
noncomputable def smoothingParameter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (ε : ℝ) : ℝ :=
  sInf { s : ℝ | 0 < s ∧
    Cslib.Crypto.DiscreteGaussian.gaussianMass (E := E) (1 / s) 0
      (↑(dualLattice L) \ {0}) ≤ ENNReal.ofReal ε }

/-- **Folded Gaussian density.** For a lattice `L` and width `s`, the periodised sum at `y`:
`∑_{v ∈ L} (s ^ finrank ℝ E)⁻¹ * gaussianFunction s 0 (y + v)`, where the Gaussian is the
repo's `gaussianFunction`. -/
noncomputable def foldedDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (s : ℝ) (y : E) : ℝ :=
  ∑' v : L, ((s ^ (Module.finrank ℝ E))⁻¹ *
    Cslib.Crypto.DiscreteGaussian.gaussianFunction (E := E) s 0 (y + (v : E)))

/-- **Uniform density.** For an integer submodule `L`, the reciprocal `1 / covolume(L)`,
where `covolume` is Mathlib's `ZLattice.covolume` with respect to Lebesgue measure
`volume`. For a full-rank lattice this is the constant density of the uniform distribution
on a fundamental domain of `L`. -/
noncomputable def uniformDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) : ℝ :=
  (ZLattice.covolume L MeasureTheory.volume)⁻¹

/-- **Statistical distance from uniform.** Half the `L¹` distance over the cell
`ZSpan.fundamentalDomain b` between `foldedDensity L s` and `uniformDensity L`:
`(1/2) ∫_{y ∈ F} |foldedDensity L s y - uniformDensity L|`. -/
noncomputable def statisticalDistance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in ZSpan.fundamentalDomain b,
    |foldedDensity L s y - uniformDensity L| ∂MeasureTheory.volume

/-- **Smoothing uniformity (Micciancio–Regev, Lemma 4.1).** Let `L` be a full-rank lattice
spanned over `ℤ` by the basis `b`, let `ε > 0`, and let `s > 0` with
`s ≥ η_ε(L) = smoothingParameter L ε`. Then a continuous Gaussian of width `s` reduced
modulo `L` is within statistical distance `ε/2` of uniform.

The distance is encoded as `statisticalDistance`: `(1/2)∫` over `ZSpan.fundamentalDomain b`
of the absolute difference between the folded periodised sum (`foldedDensity`, periodized
`s^{-n} ρ_s`) and the uniform constant (`uniformDensity`, `1/covolume`). The basis
hypothesis `hb` identifies the fundamental domain with `E ⧸ L`. Measurability instances
(`MeasurableSpace`, `BorelSpace`) and the width hypothesis `0 < s` are standard hypotheses
omitted from the terse page, supplied here for the measure-theoretic statement.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on
Gaussian Measures", SIAM Journal on Computing 37(1), 2007, Lemma 4.1. -/
public theorem_wanted smoothingParameter_uniformity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (hs : 0 < s) (hle : smoothingParameter L ε ≤ s) :
    statisticalDistance L b s ≤ ε / 2

end Cslib.Crypto.SmoothingParameter
