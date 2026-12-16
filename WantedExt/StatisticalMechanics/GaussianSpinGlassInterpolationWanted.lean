/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# Gaussian integration by parts and spin-glass interpolation

The finite-dimensional integration-by-parts identity uses a jointly Gaussian vector, not
independent coordinates. The free-energy derivative compares two independent such vectors.
Both replica weights use the same realization of the interpolating Hamiltonian.

## References

* [A. Bovier, *A short course in mean field spin glasses* (§3.1 and §3.2)]
  [bovierMeanFieldSpinGlassesCourse]
-/

@[expose] public section

namespace StatMech.SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A real function on the finite coordinate space grows subquadratically in the exponential
sense if multiplying its absolute value by `exp (-a * ‖x‖ ^ 2)` makes it tend to zero at infinity
for every positive `a`. The statement applies this condition to both the test function and its
first partial derivatives. -/
def HasSubquadraticExponentialGrowth (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    Tendsto (fun x ↦ |f x| * Real.exp (-a * ‖x‖ ^ 2)) (cocompact _) (𝓝 0)

/-- The partial derivative in coordinate `i` is the Fréchet derivative applied to the
coordinate unit vector. -/
noncomputable def coordinateDerivative (f : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) : ℝ := by
  classical
  exact fderiv ℝ f x (Pi.single i 1)

/-- The coordinate second moment of `G` under `μ`. For centered `G` these are precisely
its covariance entries. -/
noncomputable def coordinateSecondMoment (μ : Measure Ω) (G : Ω → ι → ℝ) (i j : ι) : ℝ :=
  ∫ ω, G ω i * G ω j ∂μ

/-- The square-root interpolation of two Hamiltonians with a fixed deterministic field.
The parameter of the spin-glass statement is between zero and one. -/
noncomputable def interpolatingHamiltonian (X Y : Ω → ι → ℝ) (h : ι → ℝ)
    (t : ℝ) (ω : Ω) : ι → ℝ :=
  fun i ↦ Real.sqrt t * X ω i + Real.sqrt (1 - t) * Y ω i + h i

/-- The quenched free energy: the disorder expectation of the log of the sum of the
Boltzmann weights, without division by the number of configurations. -/
noncomputable def interpolatingFreeEnergy (μ : Measure Ω) (X Y : Ω → ι → ℝ) (h : ι → ℝ)
    (t : ℝ) : ℝ :=
  ∫ ω, Real.logSumExp (interpolatingHamiltonian X Y h t ω) ∂μ

/-- At fixed disorder, draw two replicas independently with the same Gibbs weights.
For `D` the covariance difference, average `D i i - D i j` over the ordered pair `(i, j)`. -/
noncomputable def replicaCovarianceContrast (z : ι → ℝ) (D : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, Real.softmax z i * Real.softmax z j * (D i i - D i j)

/-- **Gaussian integration by parts and the spin-glass interpolation derivative.** For a centered
jointly Gaussian `G` and a continuously differentiable test function of moderate growth with
first partial derivatives of moderate growth, the expectation of `G_i * f(G)` is the covariance
row dotted with the expected partial derivatives of `f`. No covariance invertibility or
independence of the coordinates is assumed.

For independent centered Gaussian Hamiltonians `X` and `Y` on a nonempty finite configuration
space and a deterministic field `h`, the quenched free energy is differentiable on `(0, 1)`.
Its derivative is one half of the expected Gibbs replica contrast for `Cov(X) - Cov(Y)`.
If the covariance matrices have the same constant diagonal and the entries of `Cov(X)` are at
most those of `Cov(Y)`, the derivative is nonnegative and the free energy at zero is at most
its value at one. All expectations are with respect to the given disorder law.

Source: [A. Bovier, *A short course in mean field spin glasses* (§3.1, Lemma 3.1.3 and
(3.5)–(3.8); §3.2, (3.16))][bovierMeanFieldSpinGlassesCourse]. The source states integration by
parts for a differentiable function of at most polynomial growth, contracts the covariance
difference against the Hessian along the interpolation, and in (3.16) gives the off-diagonal
second derivatives of its log-partition function. The source does not prove integration by
parts under the exponential moderate-growth condition stated here, nor the two-replica form of
the log-sum-exp Hessian with a deterministic field. -/
public theorem_wanted gaussian_integration_by_parts_and_sk_interpolation (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∀ (G : Ω → ι → ℝ), HasGaussianLaw G μ → (∀ i, (∫ ω, G ω i ∂μ) = 0) →
      ∀ (f : (ι → ℝ) → ℝ), ContDiff ℝ 1 f → HasSubquadraticExponentialGrowth f →
      (∀ j, HasSubquadraticExponentialGrowth (coordinateDerivative f j)) →
      (∀ j, Integrable (fun ω ↦ coordinateDerivative f j (G ω)) μ) ∧
      ∀ i, Integrable (fun ω ↦ G ω i * f (G ω)) μ ∧
        (∫ ω, G ω i * f (G ω) ∂μ) =
          ∑ j, coordinateSecondMoment μ G i j * (∫ ω, coordinateDerivative f j (G ω) ∂μ)) ∧
    (∀ [Nonempty ι], ∀ (X Y : Ω → ι → ℝ), HasGaussianLaw X μ → HasGaussianLaw Y μ →
      IndepFun X Y μ → (∀ i, (∫ ω, X ω i ∂μ) = 0) → (∀ i, (∫ ω, Y ω i ∂μ) = 0) →
      ∀ h : ι → ℝ,
      let φ := interpolatingFreeEnergy μ X Y h
      let C_X := coordinateSecondMoment μ X
      let C_Y := coordinateSecondMoment μ Y
      let Δ := fun i j ↦ C_X i j - C_Y i j
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt φ ((1 / 2) *
          (∫ ω, replicaCovarianceContrast (interpolatingHamiltonian X Y h t ω) Δ ∂μ)) t) ∧
      ((∃ d : ℝ, ∀ i, C_X i i = d ∧ C_Y i i = d) → (∀ i j, C_X i j ≤ C_Y i j) →
        (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv φ t) ∧ φ 0 ≤ φ 1))

end StatMech.SpinGlass
