/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Measurement.FactorAnalysis
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace WantedExt.Biology.GenomicSEMWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathlibExt.Probability.Statistics.Measurement
open scoped Matrix

/-- Lower-triangular coordinates, including the diagonal, of a symmetric trait matrix. -/
abbrev VechIndex (k : ℕ) := {ij : Fin k × Fin k // ij.2 ≤ ij.1}

/-- The half-vectorization of a real `k × k` matrix `S`: the function on `VechIndex k` sending each
lower-triangular index `(i, j)`, `j ≤ i`, to `S i j`; for a symmetric `S` these are its nonredundant
entries. -/
def vech {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : VechIndex k → ℝ :=
  fun ij => S ij.val.1 ij.val.2

/-- Multivariable LD-score output for the regular inverse-weighted fitting instance.
The diagonal of `S` contains SNP heritabilities, already on liability scales for case-control
traits; its off-diagonal entries are coheritabilities. `VS` is the sampling covariance of
`vech S`: its diagonal contains squared standard errors, and its off-diagonal dependencies
include overlap between the contributing GWAS. Positive definiteness is a regularity condition
for inverse-covariance weighting, not a property of every sampling covariance matrix. -/
structure LDSCInput (k : ℕ) where
  S : Matrix (Fin k) (Fin k) ℝ
  VS : Matrix (VechIndex k) (VechIndex k) ℝ
  symmetric : S.IsSymm
  positiveDefinite : VS.PosDef

/-- The generalized weighted least-squares discrepancy between the estimate `D.S` and a model
covariance `Σ`: `(vech D.S - vech Σ)ᵀ D.VS⁻¹ (vech D.S - vech Σ)`. -/
noncomputable def discrepancy {k : ℕ} (D : LDSCInput k)
    (modelCov : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  let d := vech D.S - vech modelCov
  d ⬝ᵥ (D.VS⁻¹ *ᵥ d)

/-- Exploratory selection and confirmatory fitting on disjoint chromosome halves.
The fitted loading matrix satisfies the selected zero restrictions; permitted loadings
may still be zero. -/
structure ChromosomeFit (k q c : ℕ) (T : Type*) where
  summary : Finset (Fin (2 * c)) → LDSCInput k
  exploratory : LDSCInput k → Finset (Fin k × Fin q)
  training : Finset (Fin (2 * c))
  confirmation : Finset (Fin (2 * c))
  disjoint : Disjoint training confirmation
  cover : training ∪ confirmation = Finset.univ
  trainingCard : training.card = c
  confirmationCard : confirmation.card = c
  loading : T → Matrix (Fin k) (Fin q) ℝ
  factorCovariance : T → Matrix (Fin q) (Fin q) ℝ
  residualVariance : T → Fin k → ℝ
  estimate : T
  estimateMem : ∀ i f, (i, f) ∉ exploratory (summary training) → loading estimate i f = 0
  fit : IsMinOn
    (fun θ => discrepancy (summary confirmation)
      (factorModelCov (loading θ) (factorCovariance θ) (diagonal (residualVariance θ))))
    {θ | ∀ i f, (i, f) ∉ exploratory (summary training) → loading θ i f = 0} estimate

/-- A chi-square null law, with the zero-restriction case interpreted as a point mass at zero. -/
noncomputable def chiSquareNull (r : ℕ) : ProbabilityMeasure ℝ :=
  if h : r = 0 then ⟨Measure.dirac 0, inferInstance⟩
  else ⟨chiSquareMeasure r, isProbabilityMeasure_chiSquareMeasure (Nat.pos_of_ne_zero h)⟩

/-- A regular SNP comparison for a fixed fitted factor loading column. Marginal effects are
standardized, and their full sampling covariance can contain cross-trait dependencies.
The common pathway fits the SNP-to-indicator effects to `β • l`, so `β` is the exogenous SNP's
path to the latent factor. The independent paths saturate the SNP-to-indicator effects;
both models retain the same remaining fit statistic. -/
structure SNPFit (k m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (l : Fin k → ℝ) where
  samplingCovariance : Fin m → Matrix (Fin k) (Fin k) ℝ
  positiveDefinite : ∀ j, (samplingCovariance j).PosDef
  marginalEffect : Fin m → ℕ → Ω → Fin k → ℝ
  trueFactorEffect : Fin m → ℝ
  trueMarginalEffect : Fin m → Fin k → ℝ
  factorEffect : Fin m → ℕ → Ω → ℝ
  baselineChiSquare : Fin m → ℕ → Ω → ℝ
  commonChiSquare : Fin m → ℕ → Ω → ℝ
  independentChiSquare : Fin m → ℕ → Ω → ℝ
  marginalMeasurable : ∀ j n, Measurable (marginalEffect j n)
  factorMeasurable : ∀ j n, Measurable (factorEffect j n)
  commonMeasurable : ∀ j n, Measurable (commonChiSquare j n)
  independentMeasurable : ∀ j n, Measurable (independentChiSquare j n)
  commonFit : ∀ j n ω, IsMinOn
    (fun β : ℝ =>
      let d := marginalEffect j n ω - β • l
      d ⬝ᵥ ((samplingCovariance j)⁻¹ *ᵥ d)) Set.univ (factorEffect j n ω)
  commonStatistic : ∀ j n ω, commonChiSquare j n ω = baselineChiSquare j n ω +
    (n : ℝ) *
      (let d := marginalEffect j n ω - factorEffect j n ω • l
       d ⬝ᵥ ((samplingCovariance j)⁻¹ *ᵥ d))
  independentStatistic : ∀ j n ω,
    independentChiSquare j n ω = baselineChiSquare j n ω
  samplingAsymptotics : ∀ j, TendstoInDistribution
    (fun (n : ℕ) ω => (WithLp.equiv 2 (Fin k → ℝ)).symm
      (Real.sqrt (n : ℝ) • (marginalEffect j n ω - trueMarginalEffect j)))
    atTop id (fun _ => P) (multivariateGaussian 0 (samplingCovariance j))

/-- The difference between common-pathway and independent-pathways model chi-squares. -/
def qSNP {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Fin k → ℝ} (J : SNPFit k m Ω P l)
    (j : Fin m) (n : ℕ) (ω : Ω) : ℝ :=
  J.commonChiSquare j n ω - J.independentChiSquare j n ω

/-- The heterogeneity statistic `qSNP J j n ω` of SNP `j` strictly exceeds `threshold`: the
common-pathway model is rejected at that threshold. -/
def flagsHeterogeneity {k m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : Fin k → ℝ} (J : SNPFit k m Ω P l)
    (j : Fin m) (n : ℕ) (ω : Ω) (threshold : ℝ) : Prop :=
  threshold < qSNP J j n ω

/-- **Genomic SEM factor model and SNP tests**, in its regular generalized weighted-least-squares
form. Multivariable LD-score inputs follow the liability-scale and overlap conventions in
`LDSCInput`; positive definite `VS` makes inverse-covariance weighting nondegenerate.
`A` selects a loading pattern on one chromosome half and fits the confirmatory covariance model
on the other, with the estimate satisfying the selected zero restrictions. The latent genetic
values and residuals are square-integrable, with uncorrelated factor-residual pairs and diagonal
residual covariance, the moment conditions of the factor model.

Both chromosome halves and the genome-wide SNP collection are nonempty. The `p` indicators
permitted by the selected factor's exploratory loading pattern are exactly those indexed by
`ind`; every omitted indicator has zero fitted loading. For each standardized exogenous SNP,
`hIndicators` restricts its full `k`-trait marginal-effect vector to these indicators.
`J.commonFit` fits those effects to the fitted loading column times `J.factorEffect`, the SNP's
path to the selected latent factor. The independent-pathways comparison allows separate effects
on all these indicators. `Q_SNP` is the common-minus-independent model chi-square. Under the
regular common-pathway null it converges in distribution to chi-square with `p - 1` extra paths.
The large-value rule flags departures from factor mediation; it is a statistical rejection rule:
for effects outside the factor loading span, its rejection probability at any fixed threshold
tends to one. The factor-effect Wald test is calibrated under the common pathway and zero factor
effect for every SNP in the scan.

The regular asymptotic instance is explicit: an identifiable nonzero loading column, positive
definite marginal-effect sampling covariance, and the joint Gaussian large-sample approximation
in `SNPFit.samplingAsymptotics`. No independence between traits or between SNPs is imposed. With no
extra paths, the heterogeneity law is the point mass at zero. Structured second-order factor
covariances are included by the universally quantified refinement.

Source: A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across
14 psychiatric disorders", Nature (2025), Methods, "Genomic SEM": "Genome-wide models" and
"Multivariate GWAS", https://doi.org/10.1038/s41586-025-09820-3. The source does not prove the
generalized weighted-least-squares form, the `p - 1` degrees of freedom of the limiting law of
`Q_SNP`, the chi-square(1) limit of the factor-effect Wald statistic, or that the rejection
probability of the large-value rule tends to one. -/
public theorem_wanted genomicSEM_factorModel_and_snpTests
    (k q c m p : ℕ) (hc : 0 < c) (hm : 0 < m) (T Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ChromosomeFit k q c T)
    (G : Fin k → Ω → ℝ) (F : Fin q → Ω → ℝ) (E : Fin k → Ω → ℝ)
    (hF : ∀ f, MemLp (F f) 2 P) (hE : ∀ i, MemLp (E i) 2 P)
    (hG : ∀ i, G i =ᵐ[P] fun ω => ∑ f, A.loading A.estimate i f * F f ω + E i ω)
    (hΦ : ∀ f g, covariance (F f) (F g) P = A.factorCovariance A.estimate f g)
    (hΘ : ∀ i j, covariance (E i) (E j) P = diagonal (A.residualVariance A.estimate) i j)
    (hcross : ∀ f i, covariance (F f) (E i) P = 0)
    (f : Fin q) (ind : Fin p ↪ Fin k)
    (hind : ∀ i, (i, f) ∈ A.exploratory (A.summary A.training) ↔ i ∈ Set.range ind)
    (hl : (fun i => A.loading A.estimate (ind i) f) ≠ 0)
    (J : SNPFit p m Ω P (fun i => A.loading A.estimate (ind i) f))
    (b : Fin m → ℕ → Ω → Fin k → ℝ)
    (hIndicators : ∀ j n ω i, J.marginalEffect j n ω i = b j n ω (ind i)) :
    (fun i j => covariance (G i) (G j) P) =
      factorModelCov (A.loading A.estimate) (A.factorCovariance A.estimate)
        (diagonal (A.residualVariance A.estimate)) ∧
    (∀ (r : ℕ) (Γ : Matrix (Fin q) (Fin r) ℝ)
      (Φ₂ : Matrix (Fin r) (Fin r) ℝ) (ψ : Fin q → ℝ),
      A.factorCovariance A.estimate = factorModelCov Γ Φ₂ (diagonal ψ) →
      (fun i j => covariance (G i) (G j) P) =
        factorModelCov (A.loading A.estimate) (factorModelCov Γ Φ₂ (diagonal ψ))
          (diagonal (A.residualVariance A.estimate))) ∧
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j •
      (fun i => A.loading A.estimate (ind i) f) → TendstoInDistribution
      (fun n ω => qSNP J j n ω)
      atTop id (fun _ => P) (chiSquareNull (p - 1))) ∧
    (∀ j, J.trueMarginalEffect j = J.trueFactorEffect j •
      (fun i => A.loading A.estimate (ind i) f) → J.trueFactorEffect j = 0 →
      TendstoInDistribution
      (fun (n : ℕ) ω => (n : ℝ) * J.factorEffect j n ω ^ 2 *
        ((fun i => A.loading A.estimate (ind i) f) ⬝ᵥ
          ((J.samplingCovariance j)⁻¹ *ᵥ (fun i => A.loading A.estimate (ind i) f))))
      atTop id (fun _ => P) (chiSquareNull 1)) ∧
    (∀ j, (¬ ∃ β : ℝ, J.trueMarginalEffect j = β •
      (fun i => A.loading A.estimate (ind i) f)) → ∀ threshold : ℝ,
      Tendsto (fun n => P.real {ω | flagsHeterogeneity J j n ω threshold}) atTop (𝓝 1))

end WantedExt.Biology.GenomicSEMWanted
