/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.SmoothingParameterWanted
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace Cslib.Crypto.GaussianModLattice

set_option autoImplicit false

open MeasureTheory Module
open Cslib.Crypto.DiscreteGaussian Cslib.Crypto.SmoothingParameter
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

/-- Let `L` be an integer submodule of a finite-dimensional real inner-product space `E`,
let `s` be real and let `c ∈ E`. Let `μ` be volume on `E` with density `gaussianFunction s c`.
The measure on `E / L` is the pushforward of `μ(E)⁻¹ μ` by the quotient map. -/
noncomputable def gaussianModLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) (s : ℝ) (c : E) : FiniteMeasure (E ⧸ L.toAddSubgroup) := by
  let μ : Measure E := volume.withDensity fun x => ENNReal.ofReal (gaussianFunction s c x)
  exact ⟨((μ Set.univ)⁻¹ • μ).map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup),
    by infer_instance⟩

/-- Let `L` be an integer submodule of a finite-dimensional real inner-product space `E`.
For a real basis of `E`, let `F` be the set of points whose coordinates in that basis lie in
`[0,1)`. Restrict volume to `F`, divide by the volume of `F`, and push the resulting measure
forward by the quotient map `E → E / L`. -/
noncomputable def uniformModLattice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    FiniteMeasure (E ⧸ L.toAddSubgroup) := by
  let μ : Measure E := volume.restrict (ZSpan.fundamentalDomain b)
  exact ⟨((μ Set.univ)⁻¹ • μ).map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup),
    by infer_instance⟩

/-- **A Gaussian reduced modulo a lattice is close to uniform.** Let `L` be a full-rank
lattice in a finite-dimensional real inner-product space, `s > 0`, and `c` any center.
The total variation distance between the continuous Gaussian of width `s` and center `c`,
reduced modulo `L`, and the uniform law on `E / L` is at most
`ρ_{1/s}(L^* ∖ {0}) / 2`. For every `ε > 0`, if `s ≥ smoothingParameter L ε`,
the same distance is at most `ε / 2`.

The basis condition identifies the cell used to construct the uniform law with a fundamental
domain of `L`. Both laws are bundled finite measures. The first inequality is written in
`ℝ≥0∞` using `ENNReal.ofReal` of the nonnegative total variation distance, preserving the
Gaussian mass without converting a potentially infinite sum to a real number.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors,
Random Linear Codes, and Cryptography", Journal of the ACM 56(6), 2009. -/
public theorem_wanted gaussianModLattice_closeToUniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hb : L = Submodule.span ℤ (Set.range b)) (s : ℝ) (hs : 0 < s) (c : E) :
    let d := totalVariationDist (gaussianModLattice L s c).toMeasure
      (uniformModLattice L b).toMeasure
    ENNReal.ofReal d ≤ gaussianMass (E := E) (1 / s) 0 (↑(dualLattice L) \ {0}) / 2 ∧
      ∀ ε : ℝ, 0 < ε → smoothingParameter L ε ≤ s → d ≤ ε / 2

end Cslib.Crypto.GaussianModLattice
