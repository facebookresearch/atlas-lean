/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.LinearStateMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix
open MathlibExt.Probability.Finance.PortfolioVariance (covMatrix)

namespace Cslib.MachineLearning.Sequence.LinearStateMoments

/-- **Mean and covariance propagation with uncorrelated noise.** For the recursively
defined system `x(k+1) = A *ᵥ x(k) + B *ᵥ u(k) + w(k)`, assume that the initial state
and each noise vector have square-integrable coordinates, and that each noise vector
is uncorrelated with the initial state and all earlier noise vectors. For every `k`,
the mean update retains the deterministic input and noise mean, the current state
is uncorrelated with the current noise, and the covariance updates as
`P(k+1) = A * P(k) * Aᵀ + Q(k)`. Independence and Gaussianity are not required.

Source: B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall, 1979,
§2.2, equation (2.20), pp. 20–21, and Problem 2.4, p. 22:
https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF.
The formulas extend to the stated uncorrelatedness assumptions, arbitrary
deterministic input, and potentially nonzero noise means. -/
theorem_wanted mean_covariance_propagation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (hx₀ : ∀ i, MemLp (fun ω => x₀ ω i) 2 μ)
    (hw : ∀ k i, MemLp (fun ω => w k ω i) 2 μ)
    (hw₀ : ∀ k i j, covariance (fun ω => w k ω i) (fun ω => x₀ ω j) μ = 0)
    (hww : ∀ k j, j < k → ∀ a b,
      covariance (fun ω => w k ω a) (fun ω => w j ω b) μ = 0) :
    let x := state A B u x₀ w
    let mean := fun k i => ∫ ω, x k ω i ∂μ
    let cov := fun k => covMatrix μ (fun i ω => x k ω i)
    let Q := fun k => covMatrix μ (fun i ω => w k ω i)
    ∀ k,
      mean (k + 1) = A *ᵥ mean k + B *ᵥ u k + (fun i => ∫ ω, w k ω i ∂μ) ∧
      (∀ i j, covariance (fun ω => x k ω i) (fun ω => w k ω j) μ = 0) ∧
      cov (k + 1) = A * cov k * Aᵀ + Q k

end Cslib.MachineLearning.Sequence.LinearStateMoments
