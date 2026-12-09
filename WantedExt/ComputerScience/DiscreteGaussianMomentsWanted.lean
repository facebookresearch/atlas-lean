/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.SmoothingParameterWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

open MeasureTheory

/-- **Mean and second-moment bounds for discrete Gaussians above twice the smoothing
parameter.** Let `L` be a discrete full-rank lattice in a finite-dimensional real
inner-product space `E`, with its Borel measurable structure, and put `n = finrank ℝ E`.
Let `0 < ε < 1`, `s > 0`, `s ≥ 2 * smoothingParameter L ε`, `c : E`, and `‖u‖ = 1`.
For a probability mass function `D` on `L` satisfying
`D x = ENNReal.ofReal (gaussianFunction s c x) / gaussianMass s c L`, expectations are
Bochner integrals against `D.toMeasure`. The centered vector and its squared norm are
integrable, and
`|𝔼 ⟪x - c, u⟫| ≤ (ε / (1 - ε)) * s`,
`|𝔼[⟪x - c, u⟫²] - s² / (2 * π)| ≤ (ε / (1 - ε)) * s²`,
`‖𝔼[x - c]‖² ≤ (ε / (1 - ε))² * s² * n`, and
`𝔼 ‖x - c‖² ≤ (1 / (2 * π) + ε / (1 - ε)) * s² * n`.
The explicit positive width is the usual discrete Gaussian convention; integrability is
part of the conclusion, rather than an additional moment hypothesis.

Source: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007. -/
public theorem_wanted discreteGaussian_moment_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (s : ℝ) (hs : 0 < s)
    (hsmoothing : 2 * Cslib.Crypto.SmoothingParameter.smoothingParameter L ε ≤ s)
    (c u : E) (hu : ‖u‖ = 1) (D : PMF L)
    (hD : ∀ x : L, D x =
      ENNReal.ofReal (gaussianFunction s c (x : E)) / gaussianMass s c (L : Set E)) :
    Integrable (fun x : L => (x : E) - c) D.toMeasure ∧
    Integrable (fun x : L => ‖(x : E) - c‖ ^ 2) D.toMeasure ∧
    |∫ x : L, inner ℝ ((x : E) - c) u ∂D.toMeasure| ≤ ε / (1 - ε) * s ∧
    |(∫ x : L, (inner ℝ ((x : E) - c) u) ^ 2 ∂D.toMeasure) -
      s ^ 2 / (2 * Real.pi)| ≤ ε / (1 - ε) * s ^ 2 ∧
    ‖∫ x : L, ((x : E) - c) ∂D.toMeasure‖ ^ 2 ≤
      (ε / (1 - ε)) ^ 2 * s ^ 2 * (Module.finrank ℝ E : ℝ) ∧
    (∫ x : L, ‖(x : E) - c‖ ^ 2 ∂D.toMeasure) ≤
      (1 / (2 * Real.pi) + ε / (1 - ε)) * s ^ 2 * (Module.finrank ℝ E : ℝ)

end Cslib.Crypto.DiscreteGaussian
