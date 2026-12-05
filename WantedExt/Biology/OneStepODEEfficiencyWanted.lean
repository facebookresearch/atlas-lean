/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.OneStepODEEfficiencyWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Initial-state coordinates followed by the dynamical parameter coordinates. -/
abbrev Parameter (d p : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin p)

/-- The state space of the ODE. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The parameter Jacobian in the standard Euclidean coordinate bases. -/
noncomputable def jacobian (d p : ℕ) (x : Parameter d p → ℝ → State d)
    (η : Parameter d p) (t : ℝ) : Matrix (Fin d) (Fin d ⊕ Fin p) ℝ :=
  fun i a => (fderiv ℝ (fun v => x v t) η (EuclideanSpace.single a 1)) i

/-- Observations with additive coordinate errors. -/
noncomputable def observations {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : State d :=
  x η₀ (times j ω) + WithLp.toLp 2 (fun i => errors (i, j) ω)

/-- The least-squares score, using the adjoint of the solution's parameter derivative. -/
noncomputable def score {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Parameter d p :=
  ∑ j ∈ Finset.range n,
    (fderiv ℝ (fun v => x v (times j ω)) η).adjoint
      (observations d p x η₀ times errors j ω - x η (times j ω))

/-- The derivative of the score in parameter coordinates. -/
noncomputable def scoreDerivative {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  fun a b => (fderiv ℝ (score d p x η₀ times errors n ω) η
    (EuclideanSpace.single b 1)) a

/-- Negative empirical Gram matrix, requiring only first parameter derivatives. -/
noncomputable def gaussNewtonMatrix {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (times : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  -∑ j ∈ Finset.range n,
    (jacobian d p x η (times j ω)).transpose * jacobian d p x η (times j ω)

/-- One empirical Newton correction (`false`) or Gauss–Newton correction (`true`).
The matrix inverse is totalized to zero on singular matrices. -/
noncomputable def oneStep {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (gaussNewton : Bool) (n : ℕ) (ω : Ω) (η : Parameter d p) : Parameter d p :=
  let A := if gaussNewton then gaussNewtonMatrix d p x times n ω η
    else scoreDerivative d p x η₀ times errors n ω η
  η - Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (score d p x η₀ times errors n ω η)

/-- Residual sum of squares at a parameter value. -/
noncomputable def residualSumSquares {Ω : Type*} (d p : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (η : Parameter d p) : ℝ :=
  ∑ j ∈ Finset.range n, ‖observations d p x η₀ times errors j ω - x η (times j ω)‖ ^ 2

/-- The finite-grid candidate started at the corresponding preliminary estimator. -/
noncomputable def candidate {Ω : Type*} (d p N : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (r : Bool) (n : ℕ) (k : Fin N) (ω : Ω) : Parameter d p :=
  oneStep d p x η₀ times errors r n ω (preliminary n (grid n k) ω)

/-- The data-driven candidate associated with a chosen index; minimization is a hypothesis. -/
noncomputable def selected {Ω : Type*} (d p N : ℕ)
    (x : Parameter d p → ℝ → State d) (η₀ : Parameter d p)
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (choose : Bool → ℕ → Ω → Fin N) (r : Bool) (n : ℕ) (ω : Ω) : Parameter d p :=
  candidate d p N x η₀ times errors grid preliminary r n (choose r n ω) ω

/-- Least-squares information: the time-law mean of the Jacobian Gram matrix divided by
noise variance. -/
noncomputable def information (d p : ℕ) (x : Parameter d p → ℝ → State d)
    (timeLaw : Measure ℝ) (σ₂ : ℝ) (η : Parameter d p) :
    Matrix (Fin d ⊕ Fin p) (Fin d ⊕ Fin p) ℝ :=
  fun a b => σ₂⁻¹ * ∫ t, ∑ i : Fin d,
    jacobian d p x η t i a * jacobian d p x η t i b ∂timeLaw

/-- Root-n consistency, expressed as eventual boundedness in probability of the scaled error. -/
def RootNConsistent {Ω : Type*} [MeasurableSpace Ω] (d p : ℕ) (P : Measure Ω)
    (η₀ : Parameter d p) (estimate : ℕ → Ω → Parameter d p) : Prop :=
  ∀ δ : ENNReal, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ (n : ℕ) in atTop,
    P {ω | C < ‖Real.sqrt (n : ℝ) • (estimate n ω - η₀)‖} < δ

/-- Root-n scaling of the error about the true parameter. -/
noncomputable def scaledError {Ω : Type*} (d p : ℕ) (η₀ : Parameter d p)
    (estimate : ℕ → Ω → Parameter d p) (n : ℕ) (ω : Ω) : Parameter d p :=
  Real.sqrt (n : ℝ) • (estimate n ω - η₀)

/-- **Efficiency of the data-driven one-step ODE estimator.** For a fixed nonempty finite
smoothing grid, every deterministic grid sequence supplies a root-n consistent start.
Both the empirical Newton update and the Gauss–Newton update, selected by residual sum of
squares, converge after root-n scaling to the centered Gaussian with inverse least-squares
information covariance. This is the nonlinear least-squares limit covariance discussed in
Remark 2 of the source, with reference to van der Vaart, Example 5.27.

Parameter regularity is imposed on an open neighborhood of the compact parameter set, with
joint continuity in parameter and time of parameter derivatives through order three; no
additional time smoothness is imposed. The true parameter belongs to the compact parameter set.
Estimators and selectors are measurable, and any residual-minimizing tie choice is allowed.
Singular finite-sample corrections use the totalized matrix inverse.

Source: I. Dattner and S. Gugushvili, "Application of one-step method to parameter estimation
in ODE models", Statistica Neerlandica (2018), equations (4)–(13), Theorem 1 and Remarks 2 and 4,
https://doi.org/10.1111/stan.12124. -/
public theorem_wanted tendstoInDistribution_dataDriven_oneStep
    {Ω : Type*} [MeasurableSpace Ω] (d p N : ℕ) (hd : 0 < d) (hN : 0 < N)
    (P : Measure Ω) [IsProbabilityMeasure P] (timeLaw errorLaw : Measure ℝ)
    [IsProbabilityMeasure timeLaw] [IsProbabilityMeasure errorLaw]
    (T σ₂ : ℝ) (hT : 0 < T) (hσ₂ : 0 < σ₂)
    (H U : Set (Parameter d p)) (hH : IsCompact H) (hU : IsOpen U) (hHU : H ⊆ U)
    (η₀ : Parameter d p) (hη₀ : η₀ ∈ H)
    (F : State d → EuclideanSpace ℝ (Fin p) → State d)
    (x : Parameter d p → ℝ → State d)
    (hinitial : ∀ η ∈ U, x η 0 = WithLp.toLp 2 (fun i => η (Sum.inl i)))
    (hode : ∀ η ∈ U, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (x η) (F (x η t) (WithLp.toLp 2 (fun i => η (Sum.inr i))))
        (Set.Icc 0 T) t)
    (hC₃ : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 3 (fun η => x η t) U)
    (hjoint : ∀ k : ℕ, k ≤ 3 → ContinuousOn
      (fun q : Parameter d p × ℝ => iteratedFDeriv ℝ k (fun η => x η q.2) q.1)
      (U ×ˢ Set.Icc 0 T))
    (times : ℕ → Ω → ℝ) (errors : Fin d × ℕ → Ω → ℝ)
    (htimes : ∀ j, HasLaw (times j) timeLaw P) (htimes_indep : iIndepFun times P)
    (hsupport : timeLaw (Set.Icc 0 T) = 1)
    (herrors : ∀ a, HasLaw (errors a) errorLaw P) (herrors_indep : iIndepFun errors P)
    (hnoise_time : IndepFun (fun ω a => errors a ω) (fun ω j => times j ω) P)
    (hmean : ∫ e : ℝ, e ∂errorLaw = 0) (hsecond : MemLp (fun e : ℝ => e) 2 errorLaw)
    (hvariance : variance (fun e : ℝ => e) errorLaw = σ₂)
    (hinfo : (information d p x timeLaw σ₂ η₀).det ≠ 0)
    (grid : ℕ → Fin N → ℝ) (preliminary : ℕ → ℝ → Ω → Parameter d p)
    (hpre_meas : ∀ n k, AEMeasurable (preliminary n (grid n k)) P)
    (hroot : ∀ choices : ℕ → Fin N, RootNConsistent d p P η₀
      (fun n => preliminary n (grid n (choices n))))
    (hcandidate_meas : ∀ r n k,
      AEMeasurable (candidate d p N x η₀ times errors grid preliminary r n k) P)
    (choose : Bool → ℕ → Ω → Fin N) (hchoose_meas : ∀ r n, AEMeasurable (choose r n) P)
    (hminimum : ∀ r n, ∀ᵐ ω ∂P, ∀ k : Fin N,
      residualSumSquares d p x η₀ times errors n ω
        (selected d p N x η₀ times errors grid preliminary choose r n ω) ≤
      residualSumSquares d p x η₀ times errors n ω
        (candidate d p N x η₀ times errors grid preliminary r n k ω)) :
    ∀ r : Bool, TendstoInDistribution
      (scaledError d p η₀ (selected d p N x η₀ times errors grid preliminary choose r))
      atTop id (fun _ => P) (multivariateGaussian 0 (information d p x timeLaw σ₂ η₀)⁻¹)

end WantedExt.Biology.OneStepODEEfficiencyWanted
