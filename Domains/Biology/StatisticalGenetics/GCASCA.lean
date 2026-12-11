/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.Statistics.MixedModelEquations
import MathlibExt.Probability.Distributions.GaussianConditioning

/-!
# GCA–SCA mixed model of single-cross hybrid values

This module proves the general-combining-ability (GCA) and specific-combining-ability (SCA)
mixed model for single-cross hybrids between inbred lines of two heterotic groups.
`GeneticEffect` indexes F-parent GCA, D-parent GCA and pair-specific SCA effects;
`effectVariance` gives their group-specific variance components; `hybridDesign` is the
incidence design assigning each hybrid its parents' GCA and its pair SCA; `hybridValue`
is the genetic hybrid value as the random-effect response of the mixed model;
`hybridCovariance` is its genetic covariance `Z G Zᵀ`; `meanHeritability` is the
design-level heritability of hybrid means. The main result `gca_sca_mixed_model` proves
the hybrid-value decomposition, the independence and Gaussian laws of all effects, the
covariance decomposition into shared-index variance components, the hybrid genetic
variance, the SCA share, the heritability formula, and the structured-population
refinement with within-population effects.

Source: H. Giraud, C. Bauland, M. Falque et al., "Reciprocal Genetics: Identifying QTL for
General and Specific Combining Abilities in Hybrids Between Multiparental Populations from
Two Maize (Zea mays L.) Heterotic Groups", Genetics 207 (2017), "Variance component analysis",
Equations (1), (1.1) and (1.2), https://doi.org/10.1534/genetics.117.300305.
-/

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

/-- Evaluation of `hybridDesign` on an F-parent GCA index. -/
private theorem hybridDesign_apply_inl {F D : Type*} [DecidableEq F] [DecidableEq D] (h : F × D)
    (k : F) : hybridDesign h (.inl k) = (if h.1 = k then (1 : ℝ) else 0) := rfl

/-- Evaluation of `hybridDesign` on a D-parent GCA index. -/
private theorem hybridDesign_apply_inr_inl {F D : Type*} [DecidableEq F] [DecidableEq D]
    (h : F × D) (k' : D) :
    hybridDesign h (.inr (.inl k')) = (if h.2 = k' then (1 : ℝ) else 0) := rfl

/-- Evaluation of `hybridDesign` on a pair SCA index. -/
private theorem hybridDesign_apply_inr_inr {F D : Type*} [DecidableEq F] [DecidableEq D]
    (h p : F × D) : hybridDesign h (.inr (.inr p)) = (if h = p then (1 : ℝ) else 0) := rfl

/-- Evaluation of `effectVariance` on an F-parent GCA index. -/
private theorem effectVariance_apply_inl {F D : Type*} (σF2 σD2 σS2 : NNReal) (k : F) :
    effectVariance σF2 σD2 σS2 (.inl k : GeneticEffect F D) = (σF2 : ℝ) := rfl

/-- Evaluation of `effectVariance` on a D-parent GCA index. -/
private theorem effectVariance_apply_inr_inl {F D : Type*} (σF2 σD2 σS2 : NNReal) (k' : D) :
    effectVariance σF2 σD2 σS2 (.inr (.inl k') : GeneticEffect F D) = (σD2 : ℝ) := rfl

/-- Evaluation of `effectVariance` on a pair SCA index. -/
private theorem effectVariance_apply_inr_inr {F D : Type*} (σF2 σD2 σS2 : NNReal) (p : F × D) :
    effectVariance σF2 σD2 σS2 (.inr (.inr p)) = (σS2 : ℝ) := rfl

/-- The GCA–SCA variance components form a positive semidefinite diagonal covariance. -/
private theorem posSemidef_diagonal_effectVariance {F D : Type*} [DecidableEq F] [DecidableEq D]
    (σF2 σD2 σS2 : NNReal) :
    (diagonal (effectVariance (F := F) (D := D) σF2 σD2 σS2)).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro e
  cases e with
  | inl k => exact NNReal.coe_nonneg σF2
  | inr e => cases e with
    | inl k' => exact NNReal.coe_nonneg σD2
    | inr p => exact NNReal.coe_nonneg σS2

/-- Environment-specific residual variances form a positive semidefinite diagonal covariance. -/
private theorem posSemidef_diagonal_residual {Plot Environment : Type*} [DecidableEq Plot]
    (σE2 : Environment → NNReal) (environment : Plot → Environment) :
    (diagonal (fun i => (σE2 (environment i) : ℝ))).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact NNReal.coe_nonneg _

/-- A hybrid value is the sum of its parents' GCA and its pair SCA. -/
private theorem hybridValue_apply {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D)) (h : F × D) (ω : Ω) :
    hybridValue γ h ω = (γ ω).ofLp (.inl h.1) + (γ ω).ofLp (.inr (.inl h.2)) +
      (γ ω).ofLp (.inr (.inr h)) := by
  have hsum : hybridValue γ h ω = ∑ e, hybridDesign h e * (γ ω).ofLp e := by
    simp only [hybridValue, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct]
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hybridDesign_apply_inl, hybridDesign_apply_inr_inl, hybridDesign_apply_inr_inr,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, add_assoc]

/-- The law of hybrid values is the linear image of the Gaussian random effects. -/
private theorem map_hybridResponse {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2))) :
    P.map (fun ω => toEuclideanLin hybridDesign (γ ω)) =
      multivariateGaussian 0
        (hybridDesign * diagonal (effectVariance σF2 σD2 σS2) * hybridDesignᵀ) := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have hmeas : Measurable (toEuclideanLin (hybridDesign (F := F) (D := D))) :=
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable
  have hcomp : (fun ω => toEuclideanLin hybridDesign (γ ω)) = toEuclideanLin hybridDesign ∘ γ :=
    rfl
  rw [hcomp, ← Measure.map_map hmeas hγ, hγlaw,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ hG, map_zero]

/-- Hybrid-value covariance is the zero-residual `phenCov` instance `hybridCovariance`. -/
private theorem cov_hybridValue {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (h m : F × D) :
    cov[fun ω => hybridValue γ h ω, fun ω => hybridValue γ m ω; P] =
      hybridCovariance σF2 σD2 σS2 h m := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have hW : Measurable (fun ω => toEuclideanLin hybridDesign (γ ω)) :=
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp hγ
  have hci : Measurable (fun x : EuclideanSpace ℝ (F × D) => x.ofLp h) := by
    rw [← EuclideanSpace.coe_proj]
    exact (EuclideanSpace.proj _).continuous.measurable
  have hcj : Measurable (fun x : EuclideanSpace ℝ (F × D) => x.ofLp m) := by
    rw [← EuclideanSpace.coe_proj]
    exact (EuclideanSpace.proj _).continuous.measurable
  have hmap := map_hybridResponse P σF2 σD2 σS2 γ hγ hγlaw
  have hZG : (hybridDesign (F := F) (D := D) *
      diagonal (effectVariance (F := F) (D := D) σF2 σD2 σS2) *
      (hybridDesign (F := F) (D := D))ᵀ).PosSemidef := by
    have h := hG.mul_mul_conjTranspose_same hybridDesign
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hcov : cov[fun ω => hybridValue γ h ω, fun ω => hybridValue γ m ω; P] =
      cov[fun x : EuclideanSpace ℝ (F × D) => x.ofLp h,
        fun x : EuclideanSpace ℝ (F × D) => x.ofLp m;
        P.map (fun ω => toEuclideanLin hybridDesign (γ ω))] :=
    (covariance_map_fun hci.aestronglyMeasurable hcj.aestronglyMeasurable
      hW.aemeasurable).symm
  rw [hcov, hmap]
  have h2 : cov[fun x : EuclideanSpace ℝ (F × D) => x.ofLp h,
      fun x : EuclideanSpace ℝ (F × D) => x.ofLp m;
      multivariateGaussian 0
        (hybridDesign (F := F) (D := D) *
          diagonal (effectVariance (F := F) (D := D) σF2 σD2 σS2) *
          (hybridDesign (F := F) (D := D))ᵀ)] =
      (hybridDesign (F := F) (D := D) *
        diagonal (effectVariance (F := F) (D := D) σF2 σD2 σS2) *
        (hybridDesign (F := F) (D := D))ᵀ) h m :=
    covariance_eval_multivariateGaussian hZG h m
  rw [h2]
  simp only [hybridCovariance, phenCov, Matrix.add_apply, Matrix.zero_apply, add_zero]

/-- `hybridCovariance` is the sum of variance components for shared indices. -/
private theorem hybridCovariance_apply {F D : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] (σF2 σD2 σS2 : NNReal) (h m : F × D) :
    hybridCovariance σF2 σD2 σS2 h m =
      (if h.1 = m.1 then (σF2 : ℝ) else 0) + (if h.2 = m.2 then (σD2 : ℝ) else 0) +
        (if h.1 = m.1 ∧ h.2 = m.2 then (σS2 : ℝ) else 0) := by
  have hZG : ∀ (h : F × D) (e : GeneticEffect F D),
      (hybridDesign (F := F) (D := D) *
        diagonal (effectVariance (F := F) (D := D) σF2 σD2 σS2)) h e =
      hybridDesign h e * effectVariance σF2 σD2 σS2 e := by
    intro h e
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Fintype.sum_ite_eq']
  have hsum : hybridCovariance σF2 σD2 σS2 h m =
      ∑ e, hybridDesign m e * (hybridDesign h e * effectVariance σF2 σD2 σS2 e) := by
    simp only [hybridCovariance, phenCov, Matrix.add_apply, Matrix.zero_apply, add_zero,
      Matrix.mul_apply, Matrix.transpose_apply, hZG]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [effectVariance_apply_inl, effectVariance_apply_inr_inl, effectVariance_apply_inr_inr,
    hybridDesign_apply_inl, hybridDesign_apply_inr_inl, hybridDesign_apply_inr_inr, ite_mul,
    one_mul, zero_mul, Fintype.sum_ite_eq, add_assoc]
  simp only [Prod.ext_iff]

/-- A coordinate of a centred Gaussian vector is a centred real Gaussian. -/
private theorem map_coord_gaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → EuclideanSpace ℝ ι) (G : Matrix ι ι ℝ)
    (hG : G.PosSemidef) (hV : Measurable V)
    (hlaw : P.map V = multivariateGaussian 0 G) (g : ι) :
    P.map (fun ω => (V ω).ofLp g) = gaussianReal 0 (G g g).toNNReal := by
  have hme : Measurable (fun x : EuclideanSpace ℝ ι => x.ofLp g) := by
    rw [← EuclideanSpace.coe_proj]
    exact (EuclideanSpace.proj _).continuous.measurable
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ ι => x.ofLp g) (P.map V)
      (gaussianReal 0 (G g g).toNNReal) := by
    rw [hlaw]
    exact measurePreserving_eval_multivariateGaussian hG
  have h2 := hmp.map_eq
  rw [Measure.map_map hme hV] at h2
  exact h2

/-- F-parent GCA effects are centred Gaussian with variance `σF2`. -/
private theorem map_uF {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (σF2 σD2 σS2 : NNReal)
    (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D)) (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (k : F) : P.map (fun ω => (γ ω).ofLp (.inl k)) = gaussianReal 0 σF2 := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have h := map_coord_gaussian P γ _ hG hγ hγlaw (.inl k)
  simpa [Matrix.diagonal_apply_eq, effectVariance_apply_inl, Real.toNNReal_coe] using h

/-- D-parent GCA effects are centred Gaussian with variance `σD2`. -/
private theorem map_uD {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (σF2 σD2 σS2 : NNReal)
    (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D)) (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (k' : D) : P.map (fun ω => (γ ω).ofLp (.inr (.inl k'))) = gaussianReal 0 σD2 := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have h := map_coord_gaussian P γ _ hG hγ hγlaw (.inr (.inl k'))
  simpa [Matrix.diagonal_apply_eq, effectVariance_apply_inr_inl, Real.toNNReal_coe] using h

/-- Pair SCA effects are centred Gaussian with variance `σS2`. -/
private theorem map_s {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (σF2 σD2 σS2 : NNReal)
    (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D)) (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (h : F × D) : P.map (fun ω => (γ ω).ofLp (.inr (.inr h))) = gaussianReal 0 σS2 := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have h := map_coord_gaussian P γ _ hG hγ hγlaw (.inr (.inr h))
  simpa [Matrix.diagonal_apply_eq, effectVariance_apply_inr_inr, Real.toNNReal_coe] using h

/-- Plot residuals are centred Gaussian with environment-specific variance. -/
private theorem map_resid {Plot Environment Ω : Type*} [Fintype Plot] [DecidableEq Plot]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (σE2 : Environment → NNReal)
    (environment : Plot → Environment) (ε : Ω → EuclideanSpace ℝ Plot) (hε : Measurable ε)
    (hεlaw : P.map ε = multivariateGaussian 0 (diagonal (fun i => (σE2 (environment i) : ℝ))))
    (i : Plot) :
    P.map (fun ω => (ε ω).ofLp i) = gaussianReal 0 (σE2 (environment i)) := by
  have hR := posSemidef_diagonal_residual σE2 environment
  have h := map_coord_gaussian P ε _ hR hε hεlaw i
  simpa [Matrix.diagonal_apply_eq, Real.toNNReal_coe] using h

/-- Coordinates of independent diagonal Gaussian vectors are mutually independent. -/
private theorem iIndepFun_diagonal_coords {G Plot Ω : Type*} [Fintype G] [DecidableEq G]
    [Fintype Plot] [DecidableEq Plot] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : Ω → EuclideanSpace ℝ G) (ε : Ω → EuclideanSpace ℝ Plot) (vγ : G → ℝ) (vε : Plot → ℝ)
    (hγ : Measurable γ) (hε : Measurable ε) (hind : IndepFun γ ε P)
    (hG : (diagonal vγ).PosSemidef) (hR : (diagonal vε).PosSemidef)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal vγ))
    (hεlaw : P.map ε = multivariateGaussian 0 (diagonal vε)) (X : (G ⊕ Plot) → Ω → ℝ)
    (hX1 : ∀ g, X (.inl g) = fun ω => (γ ω).ofLp g)
    (hX2 : ∀ i, X (.inr i) = fun ω => (ε ω).ofLp i) :
    iIndepFun X P := by
  have hX : X = Sum.elim (fun g ω => (γ ω).ofLp g) (fun i ω => (ε ω).ofLp i) := by
    funext e
    cases e with
    | inl g => exact hX1 g
    | inr i => exact hX2 i
  rw [hX]
  set V : Ω → EuclideanSpace ℝ (G ⊕ Plot) :=
    fun ω => (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (γ ω, ε ω) with hVdef
  have hVmeas : Measurable V := by
    rw [hVdef]
    exact (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm.continuous.measurable.comp
      (hγ.prodMk hε)
  have hVlaw : P.map V = multivariateGaussian
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm
        ((0, 0) : EuclideanSpace ℝ G × EuclideanSpace ℝ Plot))
      (fromBlocks (diagonal vγ) 0 0 (diagonal vε)) := by
    have h := MetaMathlibExt.map_sumEquivProd_symm_of_indepFun hγ hε hind hG hR hγlaw hεlaw
    rw [hVdef]
    exact h
  have hVpsd : (fromBlocks (diagonal vγ) 0 0 (diagonal vε)).PosSemidef :=
    MetaMathlibExt.posSemidef_fromBlocks_zero hG hR
  have hVG : HasGaussianLaw V P := by
    have hI : IsGaussian (P.map V) := by rw [hVlaw]; infer_instance
    exact IsGaussian.hasGaussianLaw hVmeas.aemeasurable
  have hXG : HasGaussianLaw (fun ω (e : G ⊕ Plot) => (V ω).ofLp e) P :=
    hVG.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : G ⊕ Plot => ℝ))
  have hcovV : ∀ e e' : G ⊕ Plot,
      cov[fun ω => (V ω).ofLp e, fun ω => (V ω).ofLp e'; P] =
        fromBlocks (diagonal vγ) 0 0 (diagonal vε) e e' := by
    intro e e'
    have hci : Measurable (fun x : EuclideanSpace ℝ (G ⊕ Plot) => x.ofLp e) := by
      rw [← EuclideanSpace.coe_proj]
      exact (EuclideanSpace.proj _).continuous.measurable
    have hcj : Measurable (fun x : EuclideanSpace ℝ (G ⊕ Plot) => x.ofLp e') := by
      rw [← EuclideanSpace.coe_proj]
      exact (EuclideanSpace.proj _).continuous.measurable
    have h : cov[fun ω => (V ω).ofLp e, fun ω => (V ω).ofLp e'; P] =
        cov[fun x : EuclideanSpace ℝ (G ⊕ Plot) => x.ofLp e,
          fun x : EuclideanSpace ℝ (G ⊕ Plot) => x.ofLp e'; P.map V] :=
      (covariance_map_fun hci.aestronglyMeasurable hcj.aestronglyMeasurable
        hVmeas.aemeasurable).symm
    rw [h, hVlaw]
    exact covariance_eval_multivariateGaussian hVpsd e e'
  have hfam : Sum.elim (fun g ω => (γ ω).ofLp g) (fun i ω => (ε ω).ofLp i) =
      fun e ω => (V ω).ofLp e := by
    funext e ω
    cases e with
    | inl g => rfl
    | inr i => rfl
  rw [hfam]
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (X := fun e ω => (V ω).ofLp e) hXG ?_
  intro e e' hee
  rw [hcovV e e']
  cases e with
  | inl g =>
    cases e' with
    | inl g' =>
      have hee' : g ≠ g' := fun hh => hee (congrArg Sum.inl hh)
      simp only [Matrix.fromBlocks_apply₁₁]
      exact Matrix.diagonal_apply_ne _ hee'
    | inr i' => simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  | inr i =>
    cases e' with
    | inl g' => simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    | inr i' =>
      have hee' : i ≠ i' := fun hh => hee (congrArg Sum.inr hh)
      simp only [Matrix.fromBlocks_apply₂₂]
      exact Matrix.diagonal_apply_ne _ hee'

/-- Coordinates of a Gaussian vector are square-integrable. -/
private theorem memLp_coord {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → EuclideanSpace ℝ ι) (G : Matrix ι ι ℝ)
    (hV : Measurable V) (hlaw : P.map V = multivariateGaussian 0 G) (g : ι) :
    MemLp (fun ω => (V ω).ofLp g) 2 P := by
  have hVG : HasGaussianLaw V P := by
    have hI : IsGaussian (P.map V) := by rw [hlaw]; infer_instance
    exact IsGaussian.hasGaussianLaw hV.aemeasurable
  exact (hVG.map_fun (EuclideanSpace.proj g)).memLp_two

/-- Hybrid values are integrable, as sums of Gaussian coordinates. -/
private theorem integrable_hybridValue {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (h : F × D) : Integrable (fun ω => hybridValue γ h ω) P := by
  have hfun : (fun ω => hybridValue γ h ω) = fun ω =>
      (γ ω).ofLp (.inl h.1) + (γ ω).ofLp (.inr (.inl h.2)) + (γ ω).ofLp (.inr (.inr h)) :=
    funext fun ω => hybridValue_apply γ h ω
  rw [hfun]
  exact (((memLp_coord P γ _ hγ hγlaw _).add (memLp_coord P γ _ hγ hγlaw _)).add
    (memLp_coord P γ _ hγ hγlaw _)).integrable (by simp)

/-- The hybrid genetic variance is the sum of the variance components. -/
private theorem var_hybridValue {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (h : F × D) :
    Var[fun ω => hybridValue γ h ω; P] = (σF2 : ℝ) + σD2 + σS2 := by
  have hmeas : AEMeasurable (fun ω => hybridValue γ h ω) P :=
    (integrable_hybridValue P σF2 σD2 σS2 γ hγ hγlaw h).aemeasurable
  rw [(covariance_self hmeas).symm, cov_hybridValue P σF2 σD2 σS2 γ hγ hγlaw,
    hybridCovariance_apply σF2 σD2 σS2]
  simp

/-- Hybrids sharing only the F parent covary through the F GCA variance. -/
private theorem cov_shared_F {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (k : F) (k' m' : D) (hne : k' ≠ m') :
    cov[fun ω => hybridValue γ (k, k') ω, fun ω => hybridValue γ (k, m') ω; P] =
      (σF2 : ℝ) := by
  rw [cov_hybridValue P σF2 σD2 σS2 γ hγ hγlaw, hybridCovariance_apply σF2 σD2 σS2]
  simp [hne]

/-- Hybrids sharing only the D parent covary through the D GCA variance. -/
private theorem cov_shared_D {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (k m : F) (k' : D) (hne : k ≠ m) :
    cov[fun ω => hybridValue γ (k, k') ω, fun ω => hybridValue γ (m, k') ω; P] =
      (σD2 : ℝ) := by
  rw [cov_hybridValue P σF2 σD2 σS2 γ hγ hγlaw, hybridCovariance_apply σF2 σD2 σS2]
  simp [hne]

/-- The variance left after subtracting parental GCA is the SCA variance. -/
private theorem var_hybridValue_sub {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (h : F × D) :
    Var[fun ω => hybridValue γ h ω -
      ((γ ω).ofLp (.inl h.1) + (γ ω).ofLp (.inr (.inl h.2))); P] = (σS2 : ℝ) := by
  have hfun : (fun ω => hybridValue γ h ω -
      ((γ ω).ofLp (.inl h.1) + (γ ω).ofLp (.inr (.inl h.2)))) =
      (fun ω => (γ ω).ofLp (.inr (.inr h))) := by
    funext ω
    rw [hybridValue_apply]
    ring
  rw [hfun]
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have hci : Measurable
      (fun x : EuclideanSpace ℝ (GeneticEffect F D) => x.ofLp (.inr (.inr h))) := by
    rw [← EuclideanSpace.coe_proj]
    exact (EuclideanSpace.proj _).continuous.measurable
  have hvar : Var[fun ω => (γ ω).ofLp (.inr (.inr h)); P] =
      Var[fun x : EuclideanSpace ℝ (GeneticEffect F D) => x.ofLp (.inr (.inr h)); P.map γ] :=
    (variance_map hci.aemeasurable hγ.aemeasurable).symm
  rw [hvar, hγlaw]
  have h2 : Var[fun x : EuclideanSpace ℝ (GeneticEffect F D) => x.ofLp (.inr (.inr h));
      multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2))] =
      diagonal (effectVariance σF2 σD2 σS2) (.inr (.inr h)) (.inr (.inr h)) :=
    variance_eval_multivariateGaussian hG _
  rw [h2, Matrix.diagonal_apply_eq, effectVariance_apply_inr_inr]

/-- The SCA share is the residual variance divided by the genetic variance. -/
private theorem sca_share {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (_hpos : 0 < (σF2 : ℝ) + σD2 + σS2) (h : F × D) :
    Var[fun ω => hybridValue γ h ω -
        ((γ ω).ofLp (.inl h.1) + (γ ω).ofLp (.inr (.inl h.2))); P] /
        Var[fun ω => hybridValue γ h ω; P] =
      (σS2 : ℝ) / ((σF2 : ℝ) + σD2 + σS2) := by
  rw [var_hybridValue_sub P σF2 σD2 σS2 γ hγ hγlaw,
    var_hybridValue P σF2 σD2 σS2 γ hγ hγlaw]

/-- Design-level heritability of hybrid means from the genetic variance. -/
private theorem heritability {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (σF2 σD2 σS2 : NNReal) (γ : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγ : Measurable γ)
    (hγlaw : P.map γ = multivariateGaussian 0 (diagonal (effectVariance σF2 σD2 σS2)))
    (residualVariance averagePlots : ℝ) (_h1 : 0 ≤ residualVariance) (_h2 : 0 < averagePlots)
    (_h3 : 0 < (σF2 : ℝ) + σD2 + σS2) (h : F × D) :
    meanHeritability (Var[fun ω => hybridValue γ h ω; P]) residualVariance averagePlots =
      ((σF2 : ℝ) + σD2 + σS2) / (((σF2 : ℝ) + σD2 + σS2) + residualVariance / averagePlots) := by
  simp only [var_hybridValue P σF2 σD2 σS2 γ hγ hγlaw, meanHeritability]

/-- Fixed population effects leave hybrid covariance unchanged. -/
private theorem cov_hybridValue_star {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (FamilyF FamilyD : Type*) (familyF : F → FamilyF) (familyD : D → FamilyD)
    (α : FamilyF → ℝ) (β : FamilyD → ℝ) (interaction : FamilyF → FamilyD → ℝ)
    (σFstar2 σDstar2 σSstar2 : NNReal) (γstar : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγstar : Measurable γstar)
    (hγstarlaw : P.map γstar = multivariateGaussian 0
      (diagonal (effectVariance σFstar2 σDstar2 σSstar2))) (h m : F × D) :
    cov[fun ω => α (familyF h.1) + β (familyD h.2) + interaction (familyF h.1) (familyD h.2) +
        hybridValue γstar h ω,
      fun ω => α (familyF m.1) + β (familyD m.2) + interaction (familyF m.1) (familyD m.2) +
        hybridValue γstar m ω; P] =
      hybridCovariance σFstar2 σDstar2 σSstar2 h m := by
  have hint : Integrable (fun ω => hybridValue γstar h ω) P :=
    integrable_hybridValue P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw h
  have hintm : Integrable (fun ω => hybridValue γstar m ω) P :=
    integrable_hybridValue P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw m
  rw [covariance_const_add_left hint _, covariance_const_add_right hintm _]
  exact cov_hybridValue P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw h m

/-- Fixed population effects leave hybrid variance unchanged. -/
private theorem var_hybridValue_star {F D Ω : Type*} [Fintype F] [DecidableEq F] [Fintype D]
    [DecidableEq D] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (FamilyF FamilyD : Type*) (familyF : F → FamilyF) (familyD : D → FamilyD)
    (α : FamilyF → ℝ) (β : FamilyD → ℝ) (interaction : FamilyF → FamilyD → ℝ)
    (σFstar2 σDstar2 σSstar2 : NNReal) (γstar : Ω → EuclideanSpace ℝ (GeneticEffect F D))
    (hγstar : Measurable γstar)
    (hγstarlaw : P.map γstar = multivariateGaussian 0
      (diagonal (effectVariance σFstar2 σDstar2 σSstar2))) (h : F × D) :
    Var[fun ω => α (familyF h.1) + β (familyD h.2) + interaction (familyF h.1) (familyD h.2) +
      hybridValue γstar h ω; P] = (σFstar2 : ℝ) + σDstar2 + σSstar2 := by
  have hint : Integrable (fun ω => hybridValue γstar h ω) P :=
    integrable_hybridValue P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw h
  have hmeasc : AEMeasurable (fun ω => α (familyF h.1) + β (familyD h.2) +
      interaction (familyF h.1) (familyD h.2) + hybridValue γstar h ω) P :=
    ((integrable_const _).add hint).aemeasurable
  have hmeash : AEMeasurable (fun ω => hybridValue γstar h ω) P := hint.aemeasurable
  calc Var[fun ω => α (familyF h.1) + β (familyD h.2) + interaction (familyF h.1) (familyD h.2) +
        hybridValue γstar h ω; P]
      = cov[fun ω => α (familyF h.1) + β (familyD h.2) +
          interaction (familyF h.1) (familyD h.2) + hybridValue γstar h ω,
        fun ω => α (familyF h.1) + β (familyD h.2) + interaction (familyF h.1) (familyD h.2) +
          hybridValue γstar h ω; P] := (covariance_self hmeasc).symm
    _ = cov[fun ω => hybridValue γstar h ω, fun ω => hybridValue γstar h ω; P] := by
        rw [covariance_const_add_left hint _, covariance_const_add_right hint _]
    _ = Var[fun ω => hybridValue γstar h ω; P] := covariance_self hmeash
    _ = (σFstar2 : ℝ) + σDstar2 + σSstar2 :=
        var_hybridValue P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw h

-- The refinement statement names its hypotheses as in the main theorem below.
set_option linter.unusedVariables false in
/-- The structured-population refinement with within-population effects. -/
private theorem population_refinement {F D Plot Environment Ω : Type*} [Fintype F] [Fintype D]
    [Fintype Plot] [DecidableEq F] [DecidableEq D] [DecidableEq Plot] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σE2 : Environment → NNReal)
    (environment : Plot → Environment) (ε : Ω → EuclideanSpace ℝ Plot) (hε : Measurable ε)
    (hεlaw : P.map ε = multivariateGaussian 0
      (diagonal (fun i => (σE2 (environment i) : ℝ)))) :
    ∀ (FamilyF FamilyD : Type*) (familyF : F → FamilyF) (familyD : D → FamilyD)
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
      (∀ h, Var[Hstar h; P] = (σFstar2 : ℝ) + σDstar2 + σSstar2) := by
  intro FamilyF FamilyD familyF familyD α β interaction σFstar2 σDstar2 σSstar2 γstar hγstar
    hindstar hγstarlaw
  have hGstar := posSemidef_diagonal_effectVariance (F := F) (D := D) σFstar2 σDstar2 σSstar2
  have hR := posSemidef_diagonal_residual σE2 environment
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h ω
    change α (familyF h.1) + β (familyD h.2) + interaction (familyF h.1) (familyD h.2) +
        hybridValue γstar h ω = α (familyF h.1) + β (familyD h.2) +
        interaction (familyF h.1) (familyD h.2) + (γstar ω).ofLp (.inl h.1) +
        (γstar ω).ofLp (.inr (.inl h.2)) + (γstar ω).ofLp (.inr (.inr h))
    rw [hybridValue_apply γstar h ω]
    ring
  · exact iIndepFun_diagonal_coords P γstar ε _ _ hγstar hε hindstar hGstar hR hγstarlaw
      hεlaw _ (fun g => rfl) (fun i => rfl)
  · exact map_uF P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw
  · exact map_uD P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw
  · exact map_s P σFstar2 σDstar2 σSstar2 γstar hγstar hγstarlaw
  · intro h m
    exact ⟨cov_hybridValue_star P FamilyF FamilyD familyF familyD α β interaction σFstar2
      σDstar2 σSstar2 γstar hγstar hγstarlaw h m,
      hybridCovariance_apply σFstar2 σDstar2 σSstar2 h m⟩
  · intro h
    exact var_hybridValue_star P FamilyF FamilyD familyF familyD α β interaction σFstar2
      σDstar2 σSstar2 γstar hγstar hγstarlaw h

-- The pinned statement names the refinement hypotheses `hγstar`, `hindstar` and `hγstarlaw`,
-- which the inner proposition does not reference.
set_option linter.unusedVariables false in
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
public theorem gca_sca_mixed_model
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
      (∀ h, Var[Hstar h; P] = (σFstar2 : ℝ) + σDstar2 + σSstar2)) := by
  have hG := posSemidef_diagonal_effectVariance (F := F) (D := D) σF2 σD2 σS2
  have hR := posSemidef_diagonal_residual σE2 environment
  exact ⟨hybridValue_apply γ, fun i ω => rfl,
    iIndepFun_diagonal_coords P γ ε _ _ hγ hε hind hG hR hγlaw hεlaw _ (fun g => rfl)
      (fun i => rfl),
    map_uF P σF2 σD2 σS2 γ hγ hγlaw, map_uD P σF2 σD2 σS2 γ hγ hγlaw,
    map_s P σF2 σD2 σS2 γ hγ hγlaw, map_resid P σE2 environment ε hε hεlaw,
    fun h m => ⟨cov_hybridValue P σF2 σD2 σS2 γ hγ hγlaw h m,
      hybridCovariance_apply σF2 σD2 σS2 h m⟩,
    cov_shared_F P σF2 σD2 σS2 γ hγ hγlaw, cov_shared_D P σF2 σD2 σS2 γ hγ hγlaw,
    var_hybridValue P σF2 σD2 σS2 γ hγ hγlaw,
    var_hybridValue_sub P σF2 σD2 σS2 γ hγ hγlaw,
    sca_share P σF2 σD2 σS2 γ hγ hγlaw, heritability P σF2 σD2 σS2 γ hγ hγlaw,
    population_refinement P σE2 environment ε hε hεlaw⟩

end WantedExt.Biology.GCASCAWanted
