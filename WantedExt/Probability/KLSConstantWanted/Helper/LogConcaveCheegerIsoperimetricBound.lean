/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Thickening

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OpenProblem30004947

/-- Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The measure whose density with respect to Lebesgue measure is `f` (on the domain where
`f` is nonnegative). -/
noncomputable def densityMeasure {d : ℕ} (f : E d → ℝ) : Measure (E d) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- A measurable, nonnegative, pointwise log-concave probability density. -/
def IsLogConcaveProbabilityDensity {d : ℕ} (f : E d → ℝ) : Prop :=
  Measurable f ∧
    (∀ x, 0 ≤ f x) ∧
    densityMeasure f univ = 1 ∧
    ∀ (x y : E d) (t : ℝ),
      0 ≤ t → t ≤ 1 →
        f (t • x + (1 - t) • y) ≥
          Real.rpow (f x) t * Real.rpow (f y) (1 - t)

/-- The barycenter of a measure. -/
noncomputable def barycenter {d : ℕ} (μ : Measure (E d)) : E d :=
  ∫ x, x ∂μ

/-- The covariance operator, defined as the integral of the centered rank-one operators
`(x - m) ⊗ (x - m)`. -/
noncomputable def covarianceOperator {d : ℕ} (μ : Measure (E d)) : E d →L[ℝ] E d :=
  ∫ x, InnerProductSpace.rankOne ℝ (x - barycenter μ) (x - barycenter μ) ∂μ

/-- The operator norm of the covariance operator. -/
noncomputable def covarianceOperatorNorm {d : ℕ} (μ : Measure (E d)) : ℝ≥0 :=
  ‖covarianceOperator μ‖₊

/-- A density is isotropic when its barycenter is zero and its covariance operator is the
identity. Integrability is explicit so that the integral convention outside the integrable
case cannot create spurious isotropic densities. -/
def IsIsotropic {d : ℕ} (f : E d → ℝ) : Prop :=
  let μ := densityMeasure f
  Integrable (fun x : E d ↦ x) μ ∧
    Integrable
      (fun x : E d ↦
        InnerProductSpace.rankOne ℝ (x - barycenter μ) (x - barycenter μ)) μ ∧
    barycenter μ = 0 ∧
    covarianceOperator μ = ContinuousLinearMap.id ℝ (E d)

/-- Exterior Minkowski boundary content of `A` with respect to `μ`. -/
noncomputable def minkowskiBoundaryContent {d : ℕ} (μ : Measure (E d))
    (A : Set (E d)) : ℝ≥0∞ :=
  liminf
    (fun r : ℝ ↦ (μ (Metric.cthickening r A) - μ A) / ENNReal.ofReal r)
    (𝓝[>] (0 : ℝ))

/-- The denominator in the Cheeger ratio. -/
def cheegerDenominator {d : ℕ} (μ : Measure (E d)) (A : Set (E d)) : ℝ≥0∞ :=
  min (μ A) (μ Aᶜ)

/-- The Cheeger ratio of an admissible set. Nonmeasurable or measure-trivial sets are assigned
`∞`, so they do not lower an infimum. -/
noncomputable def cheegerRatio {d : ℕ} (μ : Measure (E d))
    (A : Set (E d)) : ℝ≥0∞ :=
  by
    classical
    exact if MeasurableSet A ∧ 0 < cheegerDenominator μ A then
      minkowskiBoundaryContent μ A / cheegerDenominator μ A
    else ⊤

/-- The Cheeger isoperimetric coefficient: the infimum of all nontrivial measurable-set
Cheeger ratios. -/
noncomputable def cheegerCoefficient {d : ℕ} (μ : Measure (E d)) : ℝ≥0∞ :=
  ⨅ A : Set (E d), cheegerRatio μ A

/-- The closed affine halfspace with normal `u` and threshold `a`. -/
def affineHalfspace {d : ℕ} (u : E d) (a : ℝ) : Set (E d) :=
  {x | ⟪u, x⟫ ≤ a}

/-- The best-halfspace Cheeger coefficient. The normal is required to be nonzero. -/
noncomputable def halfspaceCheegerCoefficient {d : ℕ} (μ : Measure (E d)) : ℝ≥0∞ :=
  ⨅ (u : E d) (_ : u ≠ 0) (a : ℝ), cheegerRatio μ (affineHalfspace u a)

/-- The KLS comparison with the best affine halfspace. -/
def HasHalfspaceKLSBound {d : ℕ} (μ : Measure (E d)) (c : ℝ≥0) : Prop :=
  (c : ℝ≥0∞) * halfspaceCheegerCoefficient μ ≤ cheegerCoefficient μ ∧ cheegerCoefficient μ ≤ halfspaceCheegerCoefficient μ

/-- The equivalent covariance-scaled KLS lower bound. -/
def HasCovarianceKLSBound {d : ℕ} (μ : Measure (E d)) (c : ℝ≥0) : Prop :=
  (c : ℝ≥0∞) / (NNReal.sqrt (covarianceOperatorNorm μ) : ℝ≥0∞) ≤ cheegerCoefficient μ

/-- A dimension-free lower bound for the Cheeger coefficient. -/
def HasCheegerLowerBound {d : ℕ} (μ : Measure (E d)) (c : ℝ≥0) : Prop :=
  (c : ℝ≥0∞) ≤ cheegerCoefficient μ

/-- The Kannan--Lovász--Simonovits conjecture, retaining its best-halfspace formulation, its
equivalent covariance-operator formulation, and its normalized isotropic formulation. In each
clause the positive constant is chosen before the dimension and is therefore universal and
dimension-free, unlike the historical `d^{o(1)}` progress. -/
def statement : Prop :=
  (∃ c : ℝ≥0, 0 < c ∧
      ∀ (d : ℕ), 0 < d →
        ∀ f : E d → ℝ,
          IsLogConcaveProbabilityDensity f →
          HasHalfspaceKLSBound (d := d) (densityMeasure f) c) ∧
    (∃ c : ℝ≥0, 0 < c ∧
      ∀ (d : ℕ), 0 < d →
        ∀ f : E d → ℝ,
          IsLogConcaveProbabilityDensity f →
          HasCovarianceKLSBound (d := d) (densityMeasure f) c) ∧
    (∃ c : ℝ≥0, 0 < c ∧
      ∀ (d : ℕ), 0 < d →
        ∀ f : E d → ℝ,
          IsLogConcaveProbabilityDensity f →
          IsIsotropic f →
          HasCheegerLowerBound (d := d) (densityMeasure f) c)

end OpenProblem30004947
