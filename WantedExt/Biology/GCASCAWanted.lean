/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel

@[expose] public section

namespace WantedExt.Biology.GCASCAWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MixedModel

/-- Distinct indices for F-parent GCA, D-parent GCA and pair-specific SCA. -/
abbrev GeneticEffect (F D : Type*) := F ⊕ (D ⊕ (F × D))

/-- The group-specific GCA and pair-specific SCA variance components. -/
def effectVariance {F D : Type*} (σF2 σD2 σS2 : NNReal) : GeneticEffect F D → ℝ
  | .inl _ => σF2
  | .inr (.inl _) => σD2
  | .inr (.inr _) => σS2

/-- Each hybrid receives the GCA of each parent and the SCA of its pair. -/
def hybridDesign {F D : Type*} [DecidableEq F] [DecidableEq D] :
    Matrix (F × D) (GeneticEffect F D) ℝ := fun h e =>
  match e with
  | .inl k => if h.1 = k then 1 else 0
  | .inr (.inl k') => if h.2 = k' then 1 else 0
  | .inr (.inr pair) => if h = pair then 1 else 0

/-- Genetic hybrid values as the random-effect response of the mixed model. -/
noncomputable def hybridValue {F D Ω : Type*} [Fintype F] [Fintype D]
    [DecidableEq F] [DecidableEq D] (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (h : F × D) (ω : Ω) : ℝ :=
  (toEuclideanLin hybridDesign (γ ω)).ofLp h

/-- Genetic covariance `Z G Zᵀ`, using the mixed model's `phenCov` with zero residuals. -/
noncomputable def hybridCovariance {F D : Type*} [Fintype F] [Fintype D]
    [DecidableEq F] [DecidableEq D] (σF2 σD2 σS2 : NNReal) : Matrix (F × D) (F × D) ℝ :=
  phenCov hybridDesign (diagonal (effectVariance σF2 σD2 σS2)) 0

/-- Design-level heritability
`geneticVariance / (geneticVariance + residualVariance / averagePlots)` of hybrid means, from the
genetic variance, an average residual variance and an average number of plots per hybrid. -/
noncomputable def meanHeritability (geneticVariance residualVariance averagePlots : ℝ) : ℝ :=
  geneticVariance / (geneticVariance + residualVariance / averagePlots)

/-- **GCA–SCA mixed model of single-cross hybrid values.** Independent centred Gaussian
F-parent GCA, D-parent GCA and pair-specific SCA effects give covariance equal to the sum of
variance components for shared indices. The genetic variance is `σF2 + σD2 + σS2`; the SCA
share is the variance left after subtracting parental GCA divided by genetic variance.
Plot responses add fixed environment effects, spatial effects and independent Gaussian
residuals with environment-specific variance. Spatial effects are left unspecified and do
not enter genetic covariance.

The finite index types describe a finite parental panel and its observed plots. Nonnegative
variance components permit degenerate Gaussian effects. Positivity is required only for
ratio interpretations. `residualVariance` and `averagePlots` are design summaries; the
heritability formula does not assert an exact mean-response variance for an unbalanced design.

The population refinement has its own within-population Gaussian effects and starred
variance components, quantified over arbitrary family assignments and deterministic
population and interaction effects. The fixed terms change means and leave covariance
unchanged. `hybridCovariance` is the zero-residual instance of
`phenCov` used by
`MathlibExt.Biology.StatisticalGenetics.MixedModel.covariance_mixedModel_response`.

Source: H. Giraud, C. Bauland, M. Falque et al., "Reciprocal Genetics: Identifying QTL for
General and Specific Combining Abilities in Hybrids Between Multiparental Populations from
Two Maize (Zea mays L.) Heterotic Groups", Genetics 207 (2017), "Variance component analysis",
Equations (1), (1.1) and (1.2), https://doi.org/10.1534/genetics.117.300305. -/
public theorem_wanted gca_sca_mixed_model
    {F D Plot Environment Ω : Type*} [Fintype F] [Fintype D] [Fintype Plot]
    [DecidableEq F] [DecidableEq D] [DecidableEq Plot] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (σE2 : Environment → NNReal)
    (environment : Plot → Environment) (hybrid : Plot → F × D)
    (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D)) (ε : Ω → EuclideanSpace ℝ Plot)
    (hγ : Measurable γ) (hε : Measurable ε) (hind : IndepFun γ ε P)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (hεlaw : P.map ε = multivariateGaussian 0
      (diagonal (fun i => (σE2 (environment i) : ℝ))))
    (μ : ℝ) (envEffect : Environment → ℝ) (spatial : Plot → Ω → ℝ) :
    let H := hybridValue γ
    let uF := fun k ω => (γ ω).ofLp (.inl k)
    let uD := fun k' ω => (γ ω).ofLp (.inr (.inl k'))
    let s := fun h ω => (γ ω).ofLp (.inr (.inr h))
    let Y := fun i ω => μ + envEffect (environment i) + H (hybrid i) ω + spatial i ω + (ε ω).ofLp i
    let σH2 : ℝ := σF2 + σD2 + σS2
    (∀ h ω, H h ω = uF h.1 ω + uD h.2 ω + s h ω) ∧
    (∀ i ω, Y i ω = μ + envEffect (environment i) + H (hybrid i) ω +
      spatial i ω + (ε ω).ofLp i) ∧
    iIndepFun (β := fun _ : GeneticEffect F D ⊕ Plot => ℝ) (fun e =>
      match e with
      | .inl g => fun ω => (γ ω).ofLp g
      | .inr i => fun ω => (ε ω).ofLp i) P ∧
    (∀ k, P.map (uF k) = gaussianReal 0 σF2) ∧
    (∀ k', P.map (uD k') = gaussianReal 0 σD2) ∧
    (∀ h, P.map (s h) = gaussianReal 0 σS2) ∧
    (∀ i, P.map (fun ω => (ε ω).ofLp i) = gaussianReal 0 (σE2 (environment i))) ∧
    (∀ h m, cov[H h, H m; P] = hybridCovariance σF2 σD2 σS2 h m ∧
      hybridCovariance σF2 σD2 σS2 h m =
        (if h.1 = m.1 then (σF2 : ℝ) else 0) +
        (if h.2 = m.2 then (σD2 : ℝ) else 0) +
        (if h.1 = m.1 ∧ h.2 = m.2 then (σS2 : ℝ) else 0)) ∧
    (∀ k k' m', k' ≠ m' → cov[H (k, k'), H (k, m'); P] = (σF2 : ℝ)) ∧
    (∀ k m k', k ≠ m → cov[H (k, k'), H (m, k'); P] = (σD2 : ℝ)) ∧
    (∀ h, Var[H h; P] = σH2) ∧
    (∀ h, Var[fun ω => H h ω - (uF h.1 ω + uD h.2 ω); P] = (σS2 : ℝ)) ∧
    (0 < σH2 → ∀ h,
      Var[fun ω => H h ω - (uF h.1 ω + uD h.2 ω); P] / Var[H h; P] =
        (σS2 : ℝ) / σH2) ∧
    (∀ residualVariance averagePlots : ℝ, 0 ≤ residualVariance → 0 < averagePlots →
      0 < σH2 → ∀ h,
        meanHeritability (Var[H h; P]) residualVariance averagePlots =
          σH2 / (σH2 + residualVariance / averagePlots)) ∧
    (∀ (FamilyF FamilyD : Type*) (familyF : F → FamilyF) (familyD : D → FamilyD)
      (α : FamilyF → ℝ) (β : FamilyD → ℝ) (interaction : FamilyF → FamilyD → ℝ)
      (σFstar2 σDstar2 σSstar2 : NNReal)
      (γstar : Ω → EuclideanSpace ℝ (GeneticEffect F D))
      (hγstar : Measurable γstar) (hindstar : IndepFun γstar ε P)
      (hγstarlaw : P.map γstar = multivariateGaussian 0
        (diagonal (effectVariance σFstar2 σDstar2 σSstar2))),
      let uFstar := fun k ω => (γstar ω).ofLp (.inl k)
      let uDstar := fun k' ω => (γstar ω).ofLp (.inr (.inl k'))
      let sstar := fun h ω => (γstar ω).ofLp (.inr (.inr h))
      let Hstar := fun h ω => α (familyF h.1) + β (familyD h.2) +
        interaction (familyF h.1) (familyD h.2) + hybridValue γstar h ω
      (∀ h ω, Hstar h ω = α (familyF h.1) + β (familyD h.2) +
        interaction (familyF h.1) (familyD h.2) +
        uFstar h.1 ω + uDstar h.2 ω + sstar h ω) ∧
      iIndepFun (β := fun _ : GeneticEffect F D ⊕ Plot => ℝ) (fun e =>
        match e with
        | .inl g => fun ω => (γstar ω).ofLp g
        | .inr i => fun ω => (ε ω).ofLp i) P ∧
      (∀ k, P.map (uFstar k) = gaussianReal 0 σFstar2) ∧
      (∀ k', P.map (uDstar k') = gaussianReal 0 σDstar2) ∧
      (∀ h, P.map (sstar h) = gaussianReal 0 σSstar2) ∧
      (∀ h m, cov[Hstar h, Hstar m; P] =
          hybridCovariance σFstar2 σDstar2 σSstar2 h m ∧
        hybridCovariance σFstar2 σDstar2 σSstar2 h m =
          (if h.1 = m.1 then (σFstar2 : ℝ) else 0) +
          (if h.2 = m.2 then (σDstar2 : ℝ) else 0) +
          (if h.1 = m.1 ∧ h.2 = m.2 then (σSstar2 : ℝ) else 0)) ∧
      (∀ h, Var[Hstar h; P] = (σFstar2 : ℝ) + σDstar2 + σSstar2))

end WantedExt.Biology.GCASCAWanted
