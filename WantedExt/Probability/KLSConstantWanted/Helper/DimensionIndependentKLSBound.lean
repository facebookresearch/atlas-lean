/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.LiminfLimsup

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OpenProblem30004948

/-- The Euclidean space `ℝ^d`. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The measure on `Ambient d` with density `ENNReal.ofReal (p x)` with respect to Lebesgue measure.
-/
noncomputable def densityMeasure {d : ℕ} (p : Ambient d → ℝ) : Measure (Ambient d) :=
  Measure.withDensity volume (fun x => ENNReal.ofReal (p x))

theorem densityMeasure_apply {d : ℕ} (p : Ambient d → ℝ)
    {S : Set (Ambient d)} (hS : MeasurableSet S) :
    densityMeasure p S = ∫⁻ x in S, ENNReal.ofReal (p x) ∂volume := by
  simp [densityMeasure, hS]

/-- `p` is measurable and nonnegative, and its density measure has total mass `1`. -/
def IsProbabilityDensity {d : ℕ} (p : Ambient d → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ densityMeasure p univ = 1

/-- `p` is log-concave: `p x ^ (1 - t) * p y ^ t ≤ p ((1 - t) • x + t • y)` for all `x`, `y` and
    `t ∈ [0, 1]`. -/
def IsLogConcave {d : ℕ} (p : Ambient d → ℝ) : Prop :=
  ∀ (x y : Ambient d) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
    Real.rpow (p x) (1 - t) * Real.rpow (p y) t ≤
      p ((1 - t) • x + t • y)

/-- `p` is a log-concave probability density. -/
def IsLogConcaveDensity {d : ℕ} (p : Ambient d → ℝ) : Prop :=
  IsProbabilityDensity p ∧ IsLogConcave p

/-- The barycenter `∫ x` of the density measure of `p`. -/
noncomputable def mean {d : ℕ} (p : Ambient d → ℝ) : Ambient d :=
  ∫ x, x ∂densityMeasure p

/-- The covariance matrix of the density measure of `p`, with entries
    `∫ (x i - mean p i) * (x j - mean p j)`. -/
noncomputable def covarianceMatrix {d : ℕ} (p : Ambient d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∫ x, (x i - mean p i) * (x j - mean p j) ∂densityMeasure p

/-- The covariance matrix of `p` as a continuous linear operator on `Ambient d`. -/
noncomputable def covarianceOperator {d : ℕ} (p : Ambient d → ℝ) :
    Ambient d →L[ℝ] Ambient d :=
  (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) (covarianceMatrix p)

/-- The operator norm of the covariance operator of `p`. -/
noncomputable def covarianceOperatorNorm {d : ℕ} (p : Ambient d → ℝ) : ℝ :=
  ‖covarianceOperator p‖

theorem covarianceMatrix_from_operator {d : ℕ} (p : Ambient d → ℝ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (covarianceOperator p) =
      covarianceMatrix p := by
  simp [covarianceOperator]

theorem covarianceOperator_from_matrix {d : ℕ} (p : Ambient d → ℝ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (covarianceOperator p)) =
      covarianceOperator p := by
  simp

/-- `p` is isotropic: its mean is `0` and its covariance matrix is the identity. -/
def IsIsotropic {d : ℕ} (p : Ambient d → ℝ) : Prop :=
  mean p = 0 ∧ covarianceMatrix p = 1

/-- The Euclidean distance `Metric.infDist x S` from `x` to `S`. -/
noncomputable def euclideanDistanceToSet {d : ℕ} (x : Ambient d)
    (S : Set (Ambient d)) : ℝ :=
  Metric.infDist x S

/-- The closed `ε`-neighborhood of `S`: the points at distance at most `ε` from `S`. -/
def closedExpansion {d : ℕ} (S : Set (Ambient d)) (ε : ℝ) : Set (Ambient d) :=
  {x | euclideanDistanceToSet x S ≤ ε}

/-- The outer Minkowski boundary measure of `S` for the density measure `μ` of `p`: the `liminf` as
    `ε → 0⁺` of `(μ (closedExpansion S ε) - μ S) / ε`. -/
noncomputable def outerBoundaryContent {d : ℕ} (p : Ambient d → ℝ)
    (S : Set (Ambient d)) : ℝ≥0∞ :=
  liminf
    (fun ε : ℝ =>
      (densityMeasure p (closedExpansion S ε) - densityMeasure p S) /
        ENNReal.ofReal ε)
    (𝓝[>] (0 : ℝ))

/-- The smaller of the density-measure masses of `S` and of its complement. -/
noncomputable def balancedMass {d : ℕ} (p : Ambient d → ℝ)
    (S : Set (Ambient d)) : ℝ≥0∞ :=
  min (densityMeasure p S) (densityMeasure p Sᶜ)

/-- `S` is measurable and both `S` and its complement have positive density-measure mass. -/
def IsCheegerAdmissible {d : ℕ} (p : Ambient d → ℝ)
    (S : Set (Ambient d)) : Prop :=
  MeasurableSet S ∧ 0 < balancedMass p S

/-- The Cheeger ratio of `S`: `outerBoundaryContent p S / balancedMass p S`. -/
noncomputable def boundaryRatio {d : ℕ} (p : Ambient d → ℝ)
    (S : Set (Ambient d)) : ℝ≥0∞ :=
  outerBoundaryContent p S / balancedMass p S

/-- The Cheeger constant of `p`: the infimum of `boundaryRatio p S` over Cheeger-admissible sets
    `S`. -/
noncomputable def cheegerCoefficient {d : ℕ} (p : Ambient d → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ S : Set (Ambient d),
    IsCheegerAdmissible p S ∧ r = boundaryRatio p S}

/-- `H` is a closed affine halfspace `{x | ⟪u, x⟫ ≤ a}` with `u ≠ 0`. -/
def IsAffineHalfspace {d : ℕ} (H : Set (Ambient d)) : Prop :=
  ∃ (u : Ambient d) (a : ℝ), u ≠ 0 ∧ H = {x | @inner ℝ (Ambient d) _ u x ≤ a}

/-- The infimum of `boundaryRatio p H` over Cheeger-admissible affine halfspaces `H`. -/
noncomputable def halfspaceCheegerCoefficient {d : ℕ}
    (p : Ambient d → ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ H : Set (Ambient d),
    IsAffineHalfspace H ∧ IsCheegerAdmissible p H ∧ r = boundaryRatio p H}

/-- The quantity `c / Real.sqrt (covarianceOperatorNorm p)`, computed in `ℝ≥0∞`. -/
noncomputable def covarianceScale {d : ℕ} (c : ℝ) (p : Ambient d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal c / ENNReal.ofReal (Real.sqrt (covarianceOperatorNorm p))

/-- The conjecture of Kannan, Lovász, and Simonovits, also called the KLS hyperplane
conjecture.  The statement records the lower bound (up to the small factors discussed
in the source) that is the paper's main goal, its universal-factor (not exact-equality)
halfspace formulation, the known upper bound witnessed by a halfspace, and the
isotropic specialization. -/
def statement : Prop :=
    let KLSLowerBound : Prop :=
      ∃ c : ℝ, 0 < c ∧
        ∀ (d : ℕ), 0 < d → ∀ p : Ambient d → ℝ,
          IsLogConcaveDensity p →
            covarianceScale c p ≤ cheegerCoefficient p
    KLSLowerBound ∧
      (KLSLowerBound →
        ∃ k : ℝ, 0 < k ∧
          ∀ (d : ℕ), 0 < d → ∀ p : Ambient d → ℝ,
            IsLogConcaveDensity p →
              ENNReal.ofReal k * halfspaceCheegerCoefficient p ≤ cheegerCoefficient p ∧
              cheegerCoefficient p ≤ halfspaceCheegerCoefficient p) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ), 0 < d → ∀ p : Ambient d → ℝ,
          IsLogConcaveDensity p →
            cheegerCoefficient p ≤ covarianceScale C p ∧
            ∃ H : Set (Ambient d),
              IsAffineHalfspace H ∧ IsCheegerAdmissible p H ∧
                boundaryRatio p H ≤ covarianceScale C p) ∧
      (KLSLowerBound →
        ∃ c₀ : ℝ, 0 < c₀ ∧
          ∀ (d : ℕ), 0 < d → ∀ p : Ambient d → ℝ,
            IsLogConcaveDensity p → IsIsotropic p →
              ENNReal.ofReal c₀ ≤ cheegerCoefficient p)

end OpenProblem30004948
