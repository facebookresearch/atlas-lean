/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import WantedExt.Analysis.WignerSemicircleWanted
public import WantedExt.Probability.LogarithmicPotentialWanted

open MeasureTheory
open scoped ENNReal
open WantedExt.Probability.LogarithmicPotential
open MathlibExt.Analysis.WignerSemicircleWanted.Analysis.WignerSemicircleProblem

namespace WantedExt.Probability.GirkoHermitization

public noncomputable def empiricalEigenvalueMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) : Measure ℂ :=
  (N : ℝ≥0∞)⁻¹ • (((Matrix.charpoly A).roots.map Measure.dirac).sum)

public noncomputable def empiricalSingularValueMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Measure ℝ :=
  (empiricalSpectralMeasureHerm
    (Matrix.isHermitian_conjTranspose_mul_self (A - z • 1))).map Real.sqrt

/-- **Girko's Hermitization identity.** The logarithmic potential of the empirical eigenvalue
measure of a square complex matrix is determined by the empirical singular-value measures of
the shifted matrices. Let `A` be an `N × N` complex matrix with `N ≥ 1`, with empirical
eigenvalue measure `μ_A = N⁻¹ ∑ δ_λ` over the roots `λ` of the characteristic polynomial of
`A` (the eigenvalues with algebraic multiplicity), and let `z ∈ ℂ` lie outside the spectrum
of `A`. Let `ν` be the empirical singular-value measure of `A - zI`, the image of the
empirical spectral measure of `(A - zI)ᴴ * (A - zI)` under `√·`. Then
`U_{μ_A}(z) = -N⁻¹ log |det (A - zI)| = -∫ log x dν(x)`.

The hypothesis `hz : (A - z • 1).det ≠ 0` states that `z` is not in the spectrum of `A`;
`N ≥ 1` is supplied as `[NeZero N]` (for `N = 0` the measures would be degenerate). Since
`ν` is supported on `[0, ∞)` — on `(0, ∞)` under `hz` — the integral over the whole line is
the integral over `[0, ∞)`.

Sources: T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132,
American Mathematical Society (2012), Chapter 2, §2.8, Lemma 2.8.1,
https://doi.org/10.1090/gsm/132; C. Bordenave and D. Chafaï, *Around the circular law*,
Probab. Surv. 9 (2012), 1–89, §4.1, Equation (4.7), and Lemma 4.3,
https://doi.org/10.1214/11-PS183. -/
public theorem_wanted girko_hermitization {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (hz : (A - z • 1).det ≠ 0) :
    logarithmicPotential (empiricalEigenvalueMeasure A) z
      = ↑(-((N : ℝ)⁻¹ * Real.log ‖(A - z • 1).det‖)) ∧
    (-(∫ x, Real.log x ∂(empiricalSingularValueMeasure A z)) : ℝ)
      = -((N : ℝ)⁻¹ * Real.log ‖(A - z • 1).det‖)

end WantedExt.Probability.GirkoHermitization
