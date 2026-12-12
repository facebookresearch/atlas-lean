/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PropensityScore
public import MathlibExt.Probability.Causality.CausalIdentification
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Calibration weighting for trial generalizability

A randomized trial is sampled from a target population by an unknown selection mechanism, while
an observational sample supplies a design-weighted estimate of target covariate moments. Calibration
weights minimize negative entropy among nonnegative trial weights that sum to one and balance chosen
covariate functions to those estimated target moments. The resulting estimator is the weighted
inverse-treatment-probability contrast in the trial.

The finite-sample declarations below record the exact convex-hull feasibility condition, including
the relative-boundary case in which some optimal weights vanish. The asymptotic statement records
Assumptions 1–6 and Theorem 1 of the source. In particular, Assumption 4 is represented by both the
`O(m⁻¹)` coordinatewise variance bound and a root-`m` multivariate Gaussian limit for the
design-weighted feature mean. The trial and observational sample sizes both tend to infinity, and
the finite exponential-tilting representation is assumed to exist with probability tending to one.

## Reference

D. Lee, S. Yang, L. Dong, X. Wang, D. Zeng and J. Cai, "Improving trial generalizability
using observational studies", *Biometrics* 79 (2023), 1213–1225,
<https://doi.org/10.1111/biom.13609>, Sections 2–3, equations (1)–(6), Assumptions 1–6 and Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped BigOperators MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (observed)
open WantedExt.Biology.PropensityScoreWanted (treatmentProbability)

namespace WantedExt.Biology.Epidemiology.CalibrationWeightingTrialGeneralizabilityWanted

noncomputable section

/-- A `p`-dimensional real covariate vector. -/
abbrev Covariate (p : ℕ) := Fin p → ℝ

/-- The event represented by a Boolean indicator. -/
def indicatorEvent {Ω : Type*} (D : Ω → Bool) : Set Ω := D ⁻¹' {true}

/-- The target-population law conditioned on trial participation. The identification assumptions
require the conditioning event to have positive probability. -/
def trialMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (δ : Ω → Bool) : Measure Ω :=
  μ[|indicatorEvent δ]

/-- The sampling score `P(δ = 1 | X = x)`, using the repository's conditional-probability
version. Values on null covariate strata are those selected by `condDistrib`. -/
def samplingScore {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (μ : Measure Ω)
    [IsFiniteMeasure μ] (δ : Ω → Bool) (X : Ω → Covariate p) : Covariate p → ℝ :=
  treatmentProbability μ δ X true

/-- The treatment propensity `P(A = 1 | X = x, δ = 1)` within the trial. Values on null trial
covariate strata are those selected by `condDistrib`. -/
def trialTreatmentPropensity {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (μ : Measure Ω)
    [IsFiniteMeasure μ] (δ A : Ω → Bool) (X : Ω → Covariate p)
    (htrial : μ (indicatorEvent δ) ≠ 0) : Covariate p → ℝ := by
  letI : IsProbabilityMeasure (trialMeasure μ δ) := cond_isProbabilityMeasure htrial
  exact treatmentProbability (trialMeasure μ δ) A X true

/-- A version of the conditional average treatment effect
`E[Y₁ - Y₀ | X = x]`, obtained from the regular conditional distribution. -/
def conditionalEffect {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → Covariate p) (Y₀ Y₁ : Ω → ℝ) : Covariate p → ℝ :=
  fun x => ∫ y : ℝ × ℝ, y.2 - y.1 ∂condDistrib (fun ω => (Y₀ ω, Y₁ ω)) X μ x

/-- The conditional average treatment effect within a positive-mass trial. -/
def trialConditionalEffect {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (μ : Measure Ω)
    [IsFiniteMeasure μ] (δ : Ω → Bool) (X : Ω → Covariate p) (Y₀ Y₁ : Ω → ℝ)
    (htrial : μ (indicatorEvent δ) ≠ 0) : Covariate p → ℝ := by
  letI : IsProbabilityMeasure (trialMeasure μ δ) := cond_isProbabilityMeasure htrial
  exact conditionalEffect (trialMeasure μ δ) X Y₀ Y₁

/-- Conditional ignorability of treatment within a positive-mass trial. -/
def TrialTreatmentIgnorable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {p : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] (δ A : Ω → Bool)
    (X : Ω → Covariate p) (Y₀ Y₁ : Ω → ℝ)
    (hX : Measurable X) (htrial : μ (indicatorEvent δ) ≠ 0) : Prop := by
  letI : IsProbabilityMeasure (trialMeasure μ δ) := cond_isProbabilityMeasure htrial
  exact CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le
    (fun ω => (Y₀ ω, Y₁ ω)) A (trialMeasure μ δ)

/-- The target-population average treatment effect `E[Y₁ - Y₀]`. -/
def targetATE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y₀ Y₁ : Ω → ℝ) : ℝ :=
  ∫ ω, Y₁ ω - Y₀ ω ∂μ

/-- Assumptions 1–3 for generalizing the randomized trial. `Y` is consistent with the two
potential outcomes; treatment is conditionally independent of them given covariates within the
trial and has propensity strictly between zero and one; the trial CATE equals the target CATE; and
the trial sampling score is positive. Measurability, integrability and positive trial mass make all
conditional laws and expectations genuine. -/
structure IdentificationAssumptions {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Covariate p)
    (δ A : Ω → Bool) (Y Y₀ Y₁ : Ω → ℝ) : Prop where
  /-- Covariates are measurable. -/
  measurable_covariate : Measurable X
  /-- Trial participation is measurable. -/
  measurable_trial : Measurable δ
  /-- Treatment is measurable. -/
  measurable_treatment : Measurable A
  /-- The observed outcome is measurable. -/
  measurable_outcome : Measurable Y
  /-- The untreated potential outcome is measurable. -/
  measurable_y0 : Measurable Y₀
  /-- The treated potential outcome is measurable. -/
  measurable_y1 : Measurable Y₁
  /-- The untreated potential outcome is integrable in the target population. -/
  integrable_y0 : Integrable Y₀ μ
  /-- The treated potential outcome is integrable in the target population. -/
  integrable_y1 : Integrable Y₁ μ
  /-- The trial has positive target-population probability. -/
  positive_trial_mass : μ (indicatorEvent δ) ≠ 0
  /-- Assumption 1: the observed outcome equals the received potential outcome. -/
  consistency : Y =ᵐ[μ] observed (indicatorEvent A) Y₀ Y₁
  /-- Assumption 2(i): randomized treatment is conditionally independent of both potential
  outcomes given covariates within the trial. -/
  treatment_ignorability :
    TrialTreatmentIgnorable μ δ A X Y₀ Y₁ measurable_covariate positive_trial_mass
  /-- Assumption 2(ii): treatment overlap within the trial. -/
  treatment_positivity : ∀ᵐ x ∂μ.map X,
    0 < trialTreatmentPropensity μ δ A X positive_trial_mass x ∧
      trialTreatmentPropensity μ δ A X positive_trial_mass x < 1
  /-- Assumption 3(i): the trial and target conditional average treatment effects agree. -/
  cate_generalizable : trialConditionalEffect μ δ X Y₀ Y₁ positive_trial_mass =ᵐ[μ.map X]
    conditionalEffect μ X Y₀ Y₁
  /-- Assumption 3(ii): every target covariate stratum has positive trial sampling score. -/
  trial_participation_positivity : ∀ᵐ x ∂μ.map X, 0 < samplingScore μ δ X x

/-! ## Finite-sample calibration weights -/

/-- The observational sample's normalized design-weighted feature mean
`(∑ dᵢ)⁻¹ ∑ dᵢ Gᵢ`. Division by a zero total weight has Lean's junk value zero; the sampling
assumptions require every design weight and the sample size to be positive. -/
def designWeightedMean {m r : ℕ} (G : Fin m → Covariate r) (d : Fin m → ℝ) : Covariate r :=
  (∑ i, d i)⁻¹ • ∑ i, d i • G i

/-- A feasible calibration weight vector is nonnegative, sums to one, and balances every feature
to the target feature mean. -/
def IsCalibrationFeasible {n r : ℕ} (G : Fin n → Covariate r) (target : Covariate r)
    (q : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ ∀ a, (∑ i, q i * G i a) = target a

/-- The negative-entropy objective `∑ qᵢ log qᵢ`; Lean's `log 0 = 0`, so a zero weight contributes
zero, the continuous boundary value of `x log x`. -/
def calibrationEntropy {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i)

/-- A calibration solution is a feasible weight vector minimizing negative entropy over all
feasible weight vectors. -/
def IsCalibrationSolution {n r : ℕ} (G : Fin n → Covariate r) (target : Covariate r)
    (q : Fin n → ℝ) : Prop :=
  IsCalibrationFeasible G target q ∧
    ∀ w, IsCalibrationFeasible G target w → calibrationEntropy q ≤ calibrationEntropy w

/-- A finite exponential-tilting representation of calibration weights, together with its score
equation. -/
def IsExponentialCalibration {n r : ℕ} (G : Fin n → Covariate r)
    (target : Covariate r) (q : Fin n → ℝ) : Prop :=
  ∃ lam : Covariate r,
    (∀ i, q i = Real.exp (dotProduct lam (G i)) /
      ∑ j, Real.exp (dotProduct lam (G j))) ∧
    ∀ a, (∑ i, Real.exp (dotProduct lam (G i)) * (G i a - target a)) = 0

open Classical in
/-- The entropy-minimizing calibration weights when a solution exists, and the zero vector
otherwise. The geometry theorem below makes this total choice canonical by proving uniqueness on
every feasible instance. -/
def calibrationWeights {n r : ℕ} (G : Fin n → Covariate r)
    (target : Covariate r) : Fin n → ℝ :=
  if h : ∃ q, IsCalibrationSolution G target q then Classical.choose h else 0

/-- The inverse-treatment-probability contrast
`A Y / π_A - (1 - A) Y / (1 - π_A)` for a Boolean treatment. -/
def treatmentIPWContrast (A : Bool) (Y piA : ℝ) : ℝ :=
  if A then Y / piA else -(Y / (1 - piA))

/-- The calibration-weighting estimator of equation (6): the calibration-weighted sum of the
trial inverse-treatment-probability contrasts. -/
def calibrationWeightingEstimator {n r : ℕ} (G : Fin n → Covariate r)
    (target : Covariate r) (A : Fin n → Bool) (Y piA : Fin n → ℝ) : ℝ :=
  ∑ i, calibrationWeights G target i * treatmentIPWContrast (A i) (Y i) (piA i)

/-- **Finite-sample calibration-weight geometry.** Feasible nonnegative weights exist exactly when
the target lies in the convex hull of the trial feature vectors, and the entropy minimizer is then
unique. If the target lies in the relative (`intrinsic`) interior, every minimizing weight is
positive and the chosen weights have the finite exponential-tilting representation and score
equation of (4)–(5). If the target lies on the relative boundary, the unique minimizer has a zero
weight and no finite exponential multiplier represents it.

Source: Lee et al. (2023), equations (2)–(5); the convex-hull and relative-boundary clauses spell
out the exact feasibility cases of that finite entropy program. -/
public theorem_wanted calibrationWeights_geometry {n r : ℕ} (G : Fin n → Covariate r)
    (target : Covariate r) :
    let hull := convexHull ℝ (Set.range G)
    ((∃ q, IsCalibrationFeasible G target q) ↔ target ∈ hull) ∧
      (target ∈ hull → ∃! q, IsCalibrationSolution G target q) ∧
      (target ∈ intrinsicInterior ℝ hull →
        IsCalibrationSolution G target (calibrationWeights G target) ∧
          (∀ i, 0 < calibrationWeights G target i) ∧
          IsExponentialCalibration G target (calibrationWeights G target)) ∧
      (target ∈ hull \ intrinsicInterior ℝ hull →
        IsCalibrationSolution G target (calibrationWeights G target) ∧
          (∃ i, calibrationWeights G target i = 0) ∧
          ¬IsExponentialCalibration G target (calibrationWeights G target))

/-! ## Sampling sequences and consistency -/

/-- Trial and observational samples on one sampling probability space. At asymptotic index `k`,
there are `n k` trial units and `m k` observational units; each observational unit has its known
design weight. -/
structure CalibrationSamples (Ω S : Type*) (n m : ℕ → ℕ) where
  /-- Units drawn into the randomized trial. -/
  trialUnit : (k : ℕ) → Fin (n k) → S → Ω
  /-- Units drawn into the observational sample. -/
  observationalUnit : (k : ℕ) → Fin (m k) → S → Ω
  /-- Known observational-sampling design weights. -/
  designWeight : (k : ℕ) → Fin (m k) → S → ℝ

/-- The normalized design-weighted observational feature mean at asymptotic index `k`. -/
def CalibrationSamples.targetFeatureMean {Ω S : Type*} {n m : ℕ → ℕ}
    (D : CalibrationSamples Ω S n m) {p r : ℕ} (X : Ω → Covariate p)
    (g : Covariate p → Covariate r) (k : ℕ) (s : S) : Covariate r :=
  designWeightedMean (fun j => g (X (D.observationalUnit k j s)))
    (fun j => D.designWeight k j s)

/-- Trial feature vectors at asymptotic index `k`. -/
def CalibrationSamples.trialFeature {Ω S : Type*} {n m : ℕ → ℕ}
    (D : CalibrationSamples Ω S n m) {p r : ℕ} (X : Ω → Covariate p)
    (g : Covariate p → Covariate r) (k : ℕ) (s : S) : Fin (n k) → Covariate r :=
  fun i => g (X (D.trialUnit k i s))

/-- The calibration-weighting estimator formed from the two samples at asymptotic index `k`. The
known treatment propensity is the exact conditional trial propensity from the population model. -/
def CalibrationSamples.estimator {Ω S : Type*} [MeasurableSpace Ω] {n m : ℕ → ℕ}
    (D : CalibrationSamples Ω S n m) {p r : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → Covariate p) (δ A : Ω → Bool) (Y : Ω → ℝ)
    (g : Covariate p → Covariate r) (htrial : μ (indicatorEvent δ) ≠ 0)
    (k : ℕ) (s : S) : ℝ :=
  calibrationWeightingEstimator (D.trialFeature X g k s) (D.targetFeatureMean X g k s)
    (fun i => A (D.trialUnit k i s)) (fun i => Y (D.trialUnit k i s))
    (fun i => trialTreatmentPropensity μ δ A X htrial (X (D.trialUnit k i s)))

/-- The target-population mean of the calibration features. -/
def meanCalibrationFeature {Ω : Type*} [MeasurableSpace Ω] {p r : ℕ} (μ : Measure Ω)
    (X : Ω → Covariate p) (g : Covariate p → Covariate r) : Covariate r :=
  ∫ ω, g (X ω) ∂μ

/-- The root-`m` scaled error of the observational design-weighted feature mean, regarded as a
Euclidean vector for its multivariate Gaussian limit. -/
def CalibrationSamples.designMeanScaledError {Ω S : Type*} [MeasurableSpace Ω]
    {n m : ℕ → ℕ} (D : CalibrationSamples Ω S n m) {p r : ℕ} (μ : Measure Ω)
    (X : Ω → Covariate p) (g : Covariate p → Covariate r) (k : ℕ) (s : S) :
    EuclideanSpace ℝ (Fin r) :=
  (WithLp.equiv 2 (Fin r → ℝ)).symm
    (Real.sqrt (m k : ℝ) • (D.targetFeatureMean X g k s - meanCalibrationFeature μ X g))

/-- The event that the observational target feature mean lies in the relative interior of the
convex hull of the trial feature vectors, so the finite exponential multiplier exists. -/
def CalibrationSamples.interiorFeasibleEvent {Ω S : Type*} {n m : ℕ → ℕ}
    (D : CalibrationSamples Ω S n m) {p r : ℕ} (X : Ω → Covariate p)
    (g : Covariate p → Covariate r) (k : ℕ) : Set S :=
  {s | D.targetFeatureMean X g k s ∈
    intrinsicInterior ℝ (convexHull ℝ (Set.range (D.trialFeature X g k s)))}

/-- Assumption 4 for the observational design-weighted feature mean: every coordinate variance is
`O(m⁻¹)`, and its root-`m` centered vector has a multivariate Gaussian limit. -/
def DesignMeanRegular {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {n m : ℕ → ℕ} (D : CalibrationSamples Ω S n m) {p r : ℕ} (P : Measure S)
    [IsProbabilityMeasure P] (μ : Measure Ω) (X : Ω → Covariate p)
    (g : Covariate p → Covariate r) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∀ᶠ k in atTop,
    variance (fun s => D.targetFeatureMean X g k s a) P ≤ C / (m k : ℝ)) ∧
  ∃ Sigma : Matrix (Fin r) (Fin r) ℝ, Sigma.PosSemidef ∧
    TendstoInDistribution (D.designMeanScaledError μ X g) atTop id (fun _ => P)
      (multivariateGaussian 0 Sigma)

/-- Sampling regularity for Theorem 1. Trial units are independent draws from the target law
conditional on trial participation, and the trial and observational samples are independent of one
another; trial and observational sample sizes diverge; design weights are positive; Assumption 4
holds; and the relative-interior feasibility event has probability tending to one. The estimator is
explicitly assumed almost-everywhere measurable, rather than silently treating the noncomputable
entropy minimizer as measurable. -/
structure CalibrationSamplingAssumptions {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {p r : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P] (X : Ω → Covariate p) (δ A : Ω → Bool)
    (Y : Ω → ℝ) (g : Covariate p → Covariate r) (n m : ℕ → ℕ)
    (D : CalibrationSamples Ω S n m) (htrial : μ (indicatorEvent δ) ≠ 0) : Prop where
  /-- Every trial sample is nonempty. -/
  positive_trial_size : ∀ k, 0 < n k
  /-- Every observational sample is nonempty. -/
  positive_observational_size : ∀ k, 0 < m k
  /-- Trial size tends to infinity. -/
  trial_size_tends_to_infinity : Tendsto n atTop atTop
  /-- Observational sample size tends to infinity. -/
  observational_size_tends_to_infinity : Tendsto m atTop atTop
  /-- Trial units are independent within every row of the triangular array. -/
  trial_independent : ∀ k, iIndepFun (D.trialUnit k) P
  /-- Every trial unit has the target-population law conditional on trial participation. -/
  trial_law : ∀ k i, HasLaw (D.trialUnit k i) (trialMeasure μ δ) P
  /-- The trial and observational samples are independent at every asymptotic index. -/
  sources_independent : ∀ k,
    IndepFun (fun s => fun i => D.trialUnit k i s)
      (fun s => (fun j => D.observationalUnit k j s, fun j => D.designWeight k j s)) P
  /-- Observational design weights are strictly positive. -/
  positive_design_weight : ∀ k i s, 0 < D.designWeight k i s
  /-- Assumption 4: variance order and root-`m` asymptotic normality of the design-weighted mean. -/
  design_mean_regular : DesignMeanRegular D P μ X g
  /-- The relative-interior feasibility event is measurable. -/
  measurable_interior_event : ∀ k, MeasurableSet (D.interiorFeasibleEvent X g k)
  /-- A finite exponential calibration multiplier exists with probability tending to one. -/
  interior_with_probability_tending_one :
    Tendsto (fun k => P.real (D.interiorFeasibleEvent X g k)) atTop (𝓝 1)
  /-- Each calibration-weighting estimator is almost-everywhere measurable. -/
  estimator_aemeasurable : ∀ k, AEMeasurable (D.estimator μ X δ A Y g htrial k) P

/-- **Identification and double-robust consistency of calibration weighting.** Let `μ` be the
target-population law, `δ` trial participation, `A` randomized treatment, `Y₀,Y₁` potential
outcomes, `Y` the observed outcome and `X` the covariates. Under Assumptions 1–3, the target ATE
`E[Y₁-Y₀]` equals the target-covariate average of the trial CATE. For independent trial draws and
an observational design-weighted feature mean satisfying Assumption 4, with both sample sizes
tending to infinity and a finite calibration multiplier existing with probability tending to one,
the equation-(6) calibration-weighting estimator is consistent in probability for the target ATE
if either the CATE is linear in the calibration features (Assumption 5) or the trial sampling score
is log-linear in them (Assumption 6).

The Assumption-4 predicate states both regularity clauses from the source: coordinate variances are
`O(m⁻¹)` and the root-`m` vector is asymptotically multivariate normal. The known treatment
propensity used by the estimator is the exact conditional trial propensity. No asymptotic
normality of the calibration-weighting estimator itself is claimed; Theorem 1 concludes only
consistency. Measurability and integrability hypotheses make the source's conditional probabilities
and expectations genuine.

Source: Lee et al. (2023), Sections 2.1–3, equations (1)–(6), Assumptions 1–6 and Theorem 1. -/
public theorem_wanted calibrationWeighting_identification_and_consistency
    {Ω S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace S]
    {p r : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (X : Ω → Covariate p) (δ A : Ω → Bool) (Y Y₀ Y₁ : Ω → ℝ)
    (g : Covariate p → Covariate r) (n m : ℕ → ℕ)
    (D : CalibrationSamples Ω S n m)
    (hID : IdentificationAssumptions μ X δ A Y Y₀ Y₁)
    (hSampling : CalibrationSamplingAssumptions P X δ A Y g n m D hID.positive_trial_mass)
    (hDoubleRobust :
      (∃ gamma : Covariate r, conditionalEffect μ X Y₀ Y₁ =ᵐ[μ.map X]
        fun x => dotProduct gamma (g x)) ∨
      (∃ eta : Covariate r, samplingScore μ δ X =ᵐ[μ.map X]
        fun x => Real.exp (dotProduct eta (g x)))) :
    targetATE μ Y₀ Y₁ =
        ∫ x, trialConditionalEffect μ δ X Y₀ Y₁ hID.positive_trial_mass x ∂μ.map X ∧
      TendstoInMeasure P
        (fun k => D.estimator μ X δ A Y g hID.positive_trial_mass k) atTop
        (fun _ => targetATE μ Y₀ Y₁)

end

end WantedExt.Biology.Epidemiology.CalibrationWeightingTrialGeneralizabilityWanted
