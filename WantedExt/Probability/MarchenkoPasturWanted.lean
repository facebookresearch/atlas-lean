/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Marchenko–Pastur distribution and its Stieltjes transform -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Probability.MarchenkoPastur

private noncomputable def lowerEdge (c : ℝ) : ℝ := (1 - Real.sqrt c) ^ 2
private noncomputable def upperEdge (c : ℝ) : ℝ := (1 + Real.sqrt c) ^ 2

private noncomputable def density (c : ℝ) : ℝ → ℝ :=
  (Set.Icc (lowerEdge c) (upperEdge c)).indicator fun x =>
    Real.sqrt ((upperEdge c - x) * (x - lowerEdge c)) / (2 * Real.pi * c * x)

private noncomputable def zeroMass (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max (1 - c⁻¹) 0)

private noncomputable def lawFormula (c : ℝ) : Measure ℝ :=
  zeroMass c • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (density c x))

private noncomputable def branchRoot (c : ℝ) (z : ℂ) : ℂ :=
  (z - (lowerEdge c : ℂ)) ^ ((2 : ℂ)⁻¹) * (z - (upperEdge c : ℂ)) ^ ((2 : ℂ)⁻¹)

private noncomputable def mpQuadratic (c : ℝ) (z w : ℂ) : ℂ :=
  (c : ℂ) * z * w ^ 2 + (z + (c : ℂ) - 1) * w + 1

private noncomputable def mpClosedForm (c : ℝ) (z : ℂ) : ℂ :=
  (1 - (c : ℂ) - z + branchRoot c z) / (2 * (c : ℂ) * z)

/-- **Marchenko–Pastur distribution and its Stieltjes transform.** For aspect ratio `c > 0`, the
unit-population-variance law on `ℝ` has edges `λ₋ = (1 - √c)²`, `λ₊ = (1 + √c)²`. Its density on
`[λ₋, λ₊]` is `√((λ₊ - x)(x - λ₋)) / (2πcx)`, and is zero outside that interval. Its point mass at
zero has weight `max (1 - c⁻¹) 0`. The full support is the spectral interval, with `{0}` adjoined
when `c > 1`, and is compact. At `c = 1` the density has an integrable inverse-square-root
singularity at zero; the chosen representative's value at a single endpoint does not matter.

For `z.im > 0`, use `m(z) = ∫ (x - z)⁻¹ dμ(x)`, not the opposite-sign Cauchy transform. This is
the unique value of positive imaginary part satisfying `czm² + (z + c - 1)m + 1 = 0`. Its
closed form is `(1 - c - z + q(z))/(2cz)` where `q(z)` is the product of the principal complex
square roots of `z - λ₋` and `z - λ₊`. This specifies the branch on the upper half-plane, not
pointwise principal square root of the product. The hypothesis `_hc` restricts the aspect ratio
to the positive source domain; the formulas need no chosen proof of positivity to be typed.

Source: Marchenko and Pastur (1967), as presented in B. Valkó, *Random Matrices*, Lectures 6–7
(2009), Theorem 1 and Remarks 2–3, for the edges, density and atom. E. Dobriban, *Efficient
Computation of Limit Spectra of Sample Covariance Matrices*, arXiv:1507.01649, §3.1, gives the
Stieltjes sign in Eq. (7) and, in Eqs. (8)–(9), the equation for the companion transform. These
sources do not prove the quadratic equation for `m`, that `m` is its unique root of positive
imaginary part, or the specific product-of-square-roots formulation stated here. -/
public def_wanted marchenkoPasturDistribution (c : ℝ) (_hc : 0 < c) :
    { μ : ProbabilityMeasure ℝ //
      (μ : Measure ℝ) = lawFormula c ∧
      Integrable (density c) (volume : Measure ℝ) ∧
      IsCompact (μ : Measure ℝ).support ∧
      (μ : Measure ℝ).support =
        Set.Icc (lowerEdge c) (upperEdge c) ∪ {x | 1 < c ∧ x = 0} ∧
      (μ : Measure ℝ) {0} = zeroMass c ∧
      ∀ z : ℂ, 0 < z.im →
        let m : ℂ := resolventTransform (μ : Measure ℝ) z
        m = mpClosedForm c z ∧ ∀ w : ℂ, (0 < w.im ∧ mpQuadratic c z w = 0) ↔ w = m }

end WantedExt.Probability.MarchenkoPastur
