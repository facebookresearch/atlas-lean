/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory Filter Matrix
open scoped BigOperators

namespace WantedExt.Economics

@[expose] public section

noncomputable section

structure InstrumentModelData (Ω : Type*) where
  kd : ℕ
  ke : ℕ
  kx : ℕ
  ke_le_kd : ke ≤ kd
  p : ℕ → ℕ
  s : ℕ → ℕ
  alpha0 : Fin kd → ℝ
  x : (n : ℕ) → Fin (n + 1) → Ω → (Fin kx → ℝ)
  d : (n : ℕ) → Fin (n + 1) → Ω → (Fin kd → ℝ)
  y : (n : ℕ) → Fin (n + 1) → Ω → ℝ
  epsilon : (n : ℕ) → Fin (n + 1) → Ω → ℝ
  optimal : ℕ → (Fin kx → ℝ) → (Fin kd → ℝ)
  technical : (n : ℕ) → (Fin kx → ℝ) → (Fin (p n) → ℝ)
  beta0 : (n : ℕ) → Fin ke → (Fin (p n) → ℝ)
  approximation : ℕ → Fin ke → (Fin kx → ℝ) → ℝ
  residual : (n : ℕ) → Fin (n + 1) → Fin ke → Ω → ℝ
  cs : ℕ → Ω → ℝ
  penalty : ℕ → Ω → ℝ
  loading : (n : ℕ) → Fin ke → Ω → (Fin (p n) → ℝ)
  betaL : (n : ℕ) → Fin ke → Ω → (Fin (p n) → ℝ)
  betaP : (n : ℕ) → Fin ke → Ω → (Fin (p n) → ℝ)
  selected : (n : ℕ) → Fin ke → Ω → Finset (Fin (p n))
  iv : ℕ → Ω → ((Fin kx → ℝ) → (Fin kd → ℝ)) → (Fin kd → ℝ)
  ideal : (n : ℕ) → Fin ke → Fin (p n) → Ω → ℝ
  fittedL : ℕ → Fin ke → Ω → (Fin kx → ℝ) → ℝ
  fittedP : ℕ → Fin ke → Ω → (Fin kx → ℝ) → ℝ
  kappaSq : ℕ → ℝ → Ω → ℝ
  phiMin : ℕ → ℕ → Ω → ℝ
  phiMax : ℕ → ℕ → Ω → ℝ
  re : Prop
  se : Prop

def empiricalMean (n : ℕ) (g : Fin (n + 1) → ℝ) : ℝ :=
  (∑ i, g i) / (n + 1 : ℝ)

def vectorSupport (p : ℕ) (b : Fin p → ℝ) : Finset (Fin p) := by
  classical
  exact (Function.support b).toFinset

def technicalSample (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (i : Fin (n + 1)) (ω : Ω) : Fin (z.p n) → ℝ :=
  z.technical n (z.x n i ω)

def ivMoment (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ) (ω : Ω)
    (A : (Fin z.kx → ℝ) → (Fin z.kd → ℝ)) : Matrix (Fin z.kd) (Fin z.kd) ℝ :=
  fun j k => empiricalMean n fun i => A (z.x n i ω) j * z.d n i ω k

def ivEstimator (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ) (ω : Ω)
    (A : (Fin z.kx → ℝ) → (Fin z.kd → ℝ)) : Fin z.kd → ℝ :=
  (ivMoment Ω z n ω A)⁻¹ *ᵥ
    (fun j => empiricalMean n fun i => A (z.x n i ω) j * z.y n i ω)

def firstStageLoss (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (l : Fin z.ke) (ω : Ω) (b : Fin (z.p n) → ℝ) : ℝ :=
  empiricalMean n fun i =>
    (z.d n i ω (l.castLE z.ke_le_kd) - dotProduct (technicalSample Ω z n i ω) b) ^ 2

def penaltyMatrix (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (l : Fin z.ke) (ω : Ω) : Matrix (Fin (z.p n)) (Fin (z.p n)) ℝ :=
  Matrix.diagonal (z.loading n l ω)

def lassoObjective (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (l : Fin z.ke) (ω : Ω) (b : Fin (z.p n) → ℝ) : ℝ :=
  firstStageLoss Ω z n l ω b + z.penalty n ω / (n + 1 : ℝ) *
    ∑ j, |(penaltyMatrix Ω z n l ω *ᵥ b) j|

def idealLoading (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (l : Fin z.ke) (j : Fin (z.p n)) (ω : Ω) : ℝ :=
  Real.sqrt (empiricalMean n fun i =>
    technicalSample Ω z n i ω j ^ 2 * z.residual n i l ω ^ 2)

def instrumentEstimate (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (b : Fin (z.p n) → ℝ) (t : Fin z.kx → ℝ) : ℝ :=
  dotProduct (z.technical n t) b

def gramMatrix (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (ω : Ω) : Matrix (Fin (z.p n)) (Fin (z.p n)) ℝ :=
  fun j k => empiricalMean n fun i =>
    technicalSample Ω z n i ω j * technicalSample Ω z n i ω k

def restrictedL1 (p : ℕ) (T : Finset (Fin p)) (b : Fin p → ℝ) : ℝ :=
  ∑ j ∈ T, |b j|

def restrictedCone (p : ℕ) (C : ℝ) (T : Finset (Fin p)) : Set (Fin p → ℝ) :=
  {b | b ≠ 0 ∧ restrictedL1 p Tᶜ b ≤ C * restrictedL1 p T b}

def quadraticForm (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) : ℝ :=
  dotProduct b (M *ᵥ b)

def restrictedValues (p s : ℕ) (C : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Set ℝ :=
  {r | ∃ T : Finset (Fin p), T.card ≤ s ∧ ∃ b ∈ restrictedCone p C T,
    r = (s : ℝ) * quadraticForm p M b / restrictedL1 p T b ^ 2}

def restrictedEigenvalueSq (p s : ℕ) (C : ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf (restrictedValues p s C M)

def sparseUnitVectors (p m : ℕ) : Set (Fin p → ℝ) :=
  {b | (vectorSupport p b).card ≤ m ∧ ∑ j, b j ^ 2 = 1}

def sparseValues (p m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : Set ℝ :=
  quadraticForm p M '' sparseUnitVectors p m

def sparseMin (p m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf (sparseValues p m M)

def sparseMax (p m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup (sparseValues p m M)

def approximationRms (Ω : Type*) (z : InstrumentModelData Ω) (n : ℕ)
    (l : Fin z.ke) (ω : Ω) : ℝ :=
  Real.sqrt (empiricalMean n fun i => z.approximation n l (z.x n i ω) ^ 2)

def boundedInProbability (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (a : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n in atTop, μ {ω | B * r n < |a n ω|} ≤ ENNReal.ofReal η

def conditionRE (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (z : InstrumentModelData Ω) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ k : ℝ, 0 < k ∧
    Tendsto (fun n => μ {ω | k ≤
      Real.sqrt (restrictedEigenvalueSq (z.p n) (z.s n) C (gramMatrix Ω z n ω))})
      atTop (nhds 1)

def conditionSE (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    (z : InstrumentModelData Ω) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
    Tendsto (fun n => μ {ω |
      lo ≤ sparseMin (z.p n) ⌈C * (z.s n : ℝ)⌉₊ (gramMatrix Ω z n ω) ∧
      sparseMax (z.p n) ⌈C * (z.s n : ℝ)⌉₊ (gramMatrix Ω z n ω) ≤ hi})
      atTop (nhds 1)

structure InstrumentModelConditions (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) (z : InstrumentModelData Ω) : Prop where
  iv_definition : ∀ n ω A, z.iv n ω A = ivEstimator Ω z n ω A
  ideal_definition : ∀ n l j ω, z.ideal n l j ω = idealLoading Ω z n l j ω
  fitted_lasso : ∀ n l ω t,
    z.fittedL n l ω t = instrumentEstimate Ω z n (z.betaL n l ω) t
  fitted_post : ∀ n l ω t,
    z.fittedP n l ω t = instrumentEstimate Ω z n (z.betaP n l ω) t
  restricted_definition : ∀ n C ω,
    z.kappaSq n C ω = restrictedEigenvalueSq (z.p n) (z.s n) C (gramMatrix Ω z n ω)
  sparse_min_definition : ∀ n m ω,
    z.phiMin n m ω = sparseMin (z.p n) m (gramMatrix Ω z n ω)
  sparse_max_definition : ∀ n m ω,
    z.phiMax n m ω = sparseMax (z.p n) m (gramMatrix Ω z n ω)
  re_events_measurable : ∀ n C k, MeasurableSet {ω | k ≤
    Real.sqrt (restrictedEigenvalueSq (z.p n) (z.s n) C (gramMatrix Ω z n ω))}
  se_events_measurable : ∀ n C lo hi, MeasurableSet {ω |
    lo ≤ sparseMin (z.p n) ⌈C * (z.s n : ℝ)⌉₊ (gramMatrix Ω z n ω) ∧
    sparseMax (z.p n) ⌈C * (z.s n : ℝ)⌉₊ (gramMatrix Ω z n ω) ≤ hi}
  re_definition : z.re ↔ conditionRE Ω μ z
  se_definition : z.se ↔ conditionSE Ω μ z
  x_measurable : ∀ n i, Measurable (z.x n i)
  optimal_measurable : ∀ n, Measurable (z.optimal n)
  technical_measurable : ∀ n, Measurable (z.technical n)
  approximation_measurable : ∀ n l, Measurable (z.approximation n l)
  cs_measurable : ∀ n, Measurable (z.cs n)
  d_integrable : ∀ n i j, Integrable (fun ω => z.d n i ω j) μ
  epsilon_integrable : ∀ n i, Integrable (z.epsilon n i) μ
  residual_integrable : ∀ n i l, Integrable (z.residual n i l) μ
  iv_model : ∀ n i, ∀ᵐ ω ∂μ,
    z.y n i ω = dotProduct (z.d n i ω) z.alpha0 + z.epsilon n i ω
  iv_moment : ∀ n i,
    condExp (MeasurableSpace.comap (z.x n i) inferInstance) μ (z.epsilon n i) =ᵐ[μ] 0
  optimal_instrument : ∀ n i j,
    (fun ω => z.optimal n (z.x n i ω) j) =ᵐ[μ]
      condExp (MeasurableSpace.comap (z.x n i) inferInstance) μ (fun ω => z.d n i ω j)
  first_stage : ∀ n i l, ∀ᵐ ω ∂μ,
    z.d n i ω (l.castLE z.ke_le_kd) =
      z.optimal n (z.x n i ω) (l.castLE z.ke_le_kd) + z.residual n i l ω
  first_stage_moment : ∀ n i l,
    condExp (MeasurableSpace.comap (z.x n i) inferInstance) μ (z.residual n i l) =ᵐ[μ] 0
  sparse_expansion : ∀ n i l, ∀ᵐ ω ∂μ,
    z.optimal n (z.x n i ω) (l.castLE z.ke_le_kd) =
      dotProduct (technicalSample Ω z n i ω) (z.beta0 n l) +
        z.approximation n l (z.x n i ω)
  sparse_support : ∀ n l, (vectorSupport (z.p n) (z.beta0 n l)).card ≤ z.s n
  sparsity_rate : Asymptotics.IsLittleO atTop (fun n => (z.s n : ℝ)) (fun n => (n + 1 : ℝ))
  approximation_bound : ∀ n, ∀ᵐ ω ∂μ,
    0 ≤ z.cs n ω ∧ ∀ l, approximationRms Ω z n l ω ≤ z.cs n ω
  approximation_rate : boundedInProbability Ω μ z.cs
    (fun n => Real.sqrt ((z.s n : ℝ) / (n + 1 : ℝ)))
  lasso_minimizer : ∀ n l, ∀ᵐ ω ∂μ,
    IsMinOn (lassoObjective Ω z n l ω) Set.univ (z.betaL n l ω)
  selected_contains : ∀ n l, ∀ᵐ ω ∂μ,
    vectorSupport (z.p n) (z.betaL n l ω) ⊆ z.selected n l ω
  post_support : ∀ n l, ∀ᵐ ω ∂μ,
    vectorSupport (z.p n) (z.betaP n l ω) ⊆ z.selected n l ω
  post_minimizer : ∀ n l, ∀ᵐ ω ∂μ,
    IsMinOn (firstStageLoss Ω z n l ω)
      {b | vectorSupport (z.p n) b ⊆ z.selected n l ω} (z.betaP n l ω)

/-- Sparse models for optimal instruments and Lasso estimation, defined as the predicate on
triangular-array data that holds exactly when the IV model, conditional-mean optimal instruments,
approximately sparse first stages, weighted Lasso and post-Lasso estimators, Gram-matrix moduli,
and RE/SE definitions satisfy `InstrumentModelConditions`.
Source: A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal
instruments with an application to eminent domain", Econometrica 80(6):2369–2429 (2012),
https://doi.org/10.3982/ECTA9626, §§2.1–2.3 and 3.1.

Index `n` denotes sample size `n + 1`; `kd` and `ke` are fixed, with the first `ke` coordinates
endogenous. Measurability of instruments, approximation functions, error bounds and probability
events, and integrability of regressors and conditional-mean errors are included to give the
source's conditional expectations and probabilities their usual meaning. Model equations,
conditional expectations, and the estimator-defining argmin and support conditions hold almost
surely. Defining formulas for the recorded derived quantities hold pointwise.

Stochastic boundedness uses the eventual probability-tail formulation of `O_P`. The IV formula
uses Mathlib's total matrix inverse, interpreted as the IV estimator on nonsingular moment
matrices. Restricted eigenvalues use an infimum; sparse extrema use infimum/supremum, agreeing
with minimum/maximum when the sparse unit set is nonempty. Empty sets and other arguments
outside the usual domains use the totalized `sInf`/`sSup` convention. Nonintegral `Cs` is rounded
up. Conditions RE and SE are predicates on the model, not assumptions imposed on every model. -/
def_wanted sparse_models_for_optimal_instruments_and_lasso_estimation (Ω : Type*)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    {P : InstrumentModelData Ω → Prop // P = InstrumentModelConditions Ω μ}

end

end

end WantedExt.Economics
