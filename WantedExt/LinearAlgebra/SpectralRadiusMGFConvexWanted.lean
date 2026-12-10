/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section

namespace WantedExt.LinearAlgebra.SpectralRadiusMGFConvexWanted

/-- The common domain of finite moment-generating functions contains zero and is convex,
and the spectral radius of a matrix of their nonnegative multiples is convex on that domain.
The random variables are measurable on a probability space. Finiteness of an MGF is expressed
by integrability of its exponential. The spectral radius is that of the complexified matrix,
which is finite for finite matrices, expressed as a real number using `ENNReal.toReal`.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833, 2022,
Section 4, p. 1816, (9), and Appendix A, p. 1823, proof of Proposition 1
(DOI: 10.3982/ECTA17984). Their proof invokes J. F. C. Kingman, "A convexity property of
positive matrices", The Quarterly Journal of Mathematics 12(1):283–284, 1961
(DOI: 10.1093/qmath/12.1.283), cited here through Beare and Toda. -/
public theorem_wanted convexOn_spectralRadius_mgf
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {n : Type*} [Fintype n] [DecidableEq n]
    (X : n → n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (c : Matrix n n ℝ) (hc : ∀ i j, 0 ≤ c i j) :
    let I : Set ℝ := {z | ∀ i j, z ∈ ProbabilityTheory.integrableExpSet (X i j) μ}
    let A : ℝ → Matrix n n ℝ :=
      fun z i j => c i j * ProbabilityTheory.mgf (X i j) μ z
    0 ∈ I ∧ ConvexOn ℝ I
      (fun z => (spectralRadius ℂ ((A z).map (algebraMap ℝ ℂ))).toReal)

end WantedExt.LinearAlgebra.SpectralRadiusMGFConvexWanted
