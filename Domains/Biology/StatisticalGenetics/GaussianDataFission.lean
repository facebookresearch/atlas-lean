/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Distributions.GaussianConditioning

/-!
# Gaussian data fission of GWAS summary statistics

Effective sample sizes, Gaussian fission and pseudo-GWAS subsampling.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Step 1, Theorem 1 and ideal/practical
pseudo-GWAS subsampling. https://doi.org/10.1038/s41588-026-02637-4.
-/

@[expose] public section

namespace WantedExt.Biology.GaussianDataFissionWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open MathlibExt.Biology.StatisticalGenetics
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

/-- The effective training sample size `n / (1 + τ²)` for full sample size `n` and fission
parameter `τ`. -/
noncomputable def trainSize (n τ : ℝ) : ℝ := n / (1 + τ ^ 2)

/-- The effective tuning sample size `n * τ² / (1 + τ²)` for full sample size `n` and fission
parameter `τ`. -/
noncomputable def tuneSize (n τ : ℝ) : ℝ := n * τ ^ 2 / (1 + τ ^ 2)

/-- The training summary vector `B ω + √(tuneSize n τ / (trainSize n τ * n)) • D^{1/2} (G ω)`,
where `D^{1/2}` is `CFC.sqrt D` (the positive semidefinite square root when `D` is positive
semidefinite). -/
noncomputable def pseudoTrain {Ω : Type*} {m : ℕ}
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin m) (Fin m) ℝ)
    (n τ : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  B ω + Real.sqrt (tuneSize n τ / (trainSize n τ * n)) •
    toEuclideanLin (CFC.sqrt D) (G ω)

/-- The tuning summary vector `B ω - √(trainSize n τ / (tuneSize n τ * n)) • D^{1/2} (G ω)`,
where `D^{1/2}` is `CFC.sqrt D` (the positive semidefinite square root when `D` is positive
semidefinite). -/
noncomputable def pseudoTune {Ω : Type*} {m : ℕ}
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin m) (Fin m) ℝ)
    (n τ : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  B ω - Real.sqrt (trainSize n τ / (tuneSize n τ * n)) •
    toEuclideanLin (CFC.sqrt D) (G ω)

private lemma scalar_identity (m : ℕ) (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    toEuclideanLin (r • (1 : Matrix (Fin m) (Fin m) ℝ)) v = r • v := by
  apply WithLp.ofLp_injective
  change (r • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ofLp v = r • ofLp v
  simp only [smul_mulVec, one_mulVec]

private lemma mix_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (μ ν : EuclideanSpace ℝ (Fin m))
    (S R : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef)
    (V Z : Ω → EuclideanSpace ℝ (Fin m)) (hV : Measurable V) (hZ : Measurable Z)
    (hind : IndepFun V Z P) (hlV : P.map V = multivariateGaussian μ S)
    (hlZ : P.map Z = multivariateGaussian ν R) (r : ℝ) :
    P.map (fun ω => V ω + r • Z ω) = multivariateGaussian (μ + r • ν) (S + r ^ 2 • R) := by
  let U := fun ω => (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (V ω, Z ω)
  have hU : Measurable U :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm.continuous.measurable.comp (hV.prodMk hZ)
  have hlU := MetaMathlibExt.map_sumEquivProd_symm_of_indepFun hV hZ hind hS hR hlV hlZ
  let A := MetaMathlibExt.blockRow (1 : Matrix (Fin m) (Fin m) ℝ)
    (r • (1 : Matrix (Fin m) (Fin m) ℝ))
  have heq : (fun ω => V ω + r • Z ω) = toEuclideanLin A ∘ U := by
    funext ω
    simp only [Function.comp_apply, A, U,
      MetaMathlibExt.toEuclideanLin_blockRow_sumEquivProd_symm,
      MetaMathlibExt.toEuclideanLin_one_apply, scalar_identity]
  rw [heq, ← Measure.map_map (MetaMathlibExt.continuous_toEuclideanLin A).measurable hU,
    hlU, MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _
      (MetaMathlibExt.posSemidef_fromBlocks_zero hS hR)]
  congr 1
  · simp only [A, MetaMathlibExt.toEuclideanLin_blockRow_sumEquivProd_symm,
      MetaMathlibExt.toEuclideanLin_one_apply, scalar_identity]
  · rw [MetaMathlibExt.blockRow_mul_mul_transpose]
    simp [pow_two, smul_smul]

private lemma mix_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (μ ν : EuclideanSpace ℝ (Fin m))
    (S R : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef)
    (V Z : Ω → EuclideanSpace ℝ (Fin m)) (hV : Measurable V) (hZ : Measurable Z)
    (hind : IndepFun V Z P) (hlV : P.map V = multivariateGaussian μ S)
    (hlZ : P.map Z = multivariateGaussian ν R) (r s : ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) :
    cov[fun ω => ⟪a, V ω + r • Z ω⟫, fun ω => ⟪b, V ω + s • Z ω⟫; P] =
      ofLp a ⬝ᵥ ((S + (r * s) • R) *ᵥ ofLp b) := by
  let U := fun ω => (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (V ω, Z ω)
  have hU : Measurable U :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm.continuous.measurable.comp (hV.prodMk hZ)
  have hlU := MetaMathlibExt.map_sumEquivProd_symm_of_indepFun hV hZ hind hS hR hlV hlZ
  let A := MetaMathlibExt.blockRow (1 : Matrix (Fin m) (Fin m) ℝ)
    (r • (1 : Matrix (Fin m) (Fin m) ℝ))
  let B := MetaMathlibExt.blockRow (1 : Matrix (Fin m) (Fin m) ℝ)
    (s • (1 : Matrix (Fin m) (Fin m) ℝ))
  have ha (ω : Ω) : V ω + r • Z ω = toEuclideanLin A (U ω) := by
    simp only [A, U, MetaMathlibExt.toEuclideanLin_blockRow_sumEquivProd_symm,
      MetaMathlibExt.toEuclideanLin_one_apply, scalar_identity]
  have hb (ω : Ω) : V ω + s • Z ω = toEuclideanLin B (U ω) := by
    simp only [B, U, MetaMathlibExt.toEuclideanLin_blockRow_sumEquivProd_symm,
      MetaMathlibExt.toEuclideanLin_one_apply, scalar_identity]
  have h1 (ω : Ω) : ⟪a, V ω + r • Z ω⟫ = ⟪toEuclideanLin Aᵀ a, U ω⟫ := by
    rw [ha, real_inner_comm, MetaMathlibExt.inner_toEuclideanLin, real_inner_comm]
  have h2 (ω : Ω) : ⟪b, V ω + s • Z ω⟫ = ⟪toEuclideanLin Bᵀ b, U ω⟫ := by
    rw [hb, real_inner_comm, MetaMathlibExt.inner_toEuclideanLin, real_inner_comm]
  simp_rw [h1, h2]
  rw [MetaMathlibExt.covariance_inner_of_map_eq hU
    (MetaMathlibExt.posSemidef_fromBlocks_zero hS hR) hlU]
  change (Aᵀ *ᵥ ofLp a) ⬝ᵥ (fromBlocks S 0 0 R) *ᵥ (Bᵀ *ᵥ ofLp b) = _
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  congr 2
  rw [MetaMathlibExt.blockRow_mul_mul_transpose]
  simp [smul_smul, mul_comm]

private lemma mix_gaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (V Z : Ω → EuclideanSpace ℝ (Fin m))
    (hV : HasGaussianLaw V P) (hZ : HasGaussianLaw Z P) (hind : IndepFun V Z P)
    (r s : ℝ) : HasGaussianLaw (fun ω => (V ω + r • Z ω, V ω + s • Z ω)) P := by
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
  exact (hind.hasGaussianLaw hV hZ).map_fun ((fst + r • snd).prod (fst + s • snd))

private lemma gaussian_of_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (V : Ω → EuclideanSpace ℝ (Fin m))
    (hV : Measurable V) (μ : EuclideanSpace ℝ (Fin m)) (S : Matrix (Fin m) (Fin m) ℝ)
    (hlV : P.map V = multivariateGaussian μ S) : HasGaussianLaw V P :=
  (show HasLaw V (multivariateGaussian μ S) P from ⟨hV.aemeasurable, hlV⟩).hasGaussianLaw

private lemma fission {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (μ : EuclideanSpace ℝ (Fin m)) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef)
    (V Z : Ω → EuclideanSpace ℝ (Fin m)) (hV : Measurable V) (hZ : Measurable Z)
    (hind : IndepFun V Z P) (hlV : P.map V = multivariateGaussian μ S)
    (hlZ : P.map Z = multivariateGaussian 0 S) :
    IndepFun (fun ω => V ω + τ • Z ω) (fun ω => V ω - τ⁻¹ • Z ω) P ∧
    P.map (fun ω => V ω + τ • Z ω) = multivariateGaussian μ ((1 + τ ^ 2) • S) ∧
    P.map (fun ω => V ω - τ⁻¹ • Z ω) = multivariateGaussian μ ((1 + (τ⁻¹) ^ 2) • S) := by
  have hg := mix_gaussian P m V Z (gaussian_of_law P m V hV μ S hlV)
    (gaussian_of_law P m Z hZ 0 S hlZ) hind τ (-τ⁻¹)
  have hi := hg.indepFun_of_covariance_inner (fun a b => by
    rw [mix_covariance P m μ 0 S S hS hS V Z hV hZ hind hlV hlZ]
    rw [mul_neg, mul_inv_cancel₀ hτ.ne', neg_smul, one_smul, add_neg_cancel,
      zero_mulVec, dotProduct_zero])
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg, neg_smul] using hi
  · simpa [add_smul] using mix_law P m μ 0 S S hS hS V Z hV hZ hind hlV hlZ τ
  · simpa [sub_eq_add_neg, neg_smul, add_smul] using
      mix_law P m μ 0 S S hS hS V Z hV hZ hind hlV hlZ (-τ⁻¹)

private lemma sizes (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ) :
    0 < trainSize n τ ∧ 0 < tuneSize n τ ∧
    trainSize n τ + tuneSize n τ = n ∧ τ ^ 2 = tuneSize n τ / trainSize n τ := by
  have hd : 0 < 1 + τ ^ 2 := by positivity
  refine ⟨div_pos hn hd, div_pos (mul_pos hn (sq_pos_of_pos hτ)) hd, ?_, ?_⟩
  · unfold trainSize tuneSize
    field_simp
  · unfold trainSize tuneSize
    field_simp

private lemma coefficients (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ) :
    let r := Real.sqrt (tuneSize n τ / (trainSize n τ * n))
    let s := Real.sqrt (trainSize n τ / (tuneSize n τ * n))
    n⁻¹ + r ^ 2 = (trainSize n τ)⁻¹ ∧
    n⁻¹ + s ^ 2 = (tuneSize n τ)⁻¹ ∧ r * s = n⁻¹ := by
  obtain ⟨htr, htu, _, _⟩ := sizes n τ hn hτ
  have hr := div_pos htu (mul_pos htr hn)
  have hs := div_pos htr (mul_pos htu hn)
  dsimp only
  rw [Real.sq_sqrt hr.le, Real.sq_sqrt hs.le]
  refine ⟨?_, ?_, ?_⟩
  · unfold trainSize tuneSize
    field_simp
  · unfold trainSize tuneSize
    field_simp
    ring
  · rw [← Real.sqrt_mul hr.le]
    have h : tuneSize n τ / (trainSize n τ * n) *
        (trainSize n τ / (tuneSize n τ * n)) = (n⁻¹) ^ 2 := by
      field_simp
    rw [h, Real.sqrt_sq (inv_nonneg.mpr hn.le)]

private lemma ld_eq (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    PolygenicRiskScore.ldMatrix X = (n : ℝ)⁻¹ • (Xᵀ * X) := by
  ext j k
  simp [PolygenicRiskScore.ldMatrix_apply, LDScore.ldCorr, Matrix.mul_apply,
    div_eq_mul_inv, mul_comm]

private lemma marginal_eq (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ)
    (hX : LDScore.IsStandardized X) (y : Fin n → ℝ) :
    GenomicPrediction.marginalEstimate X y = (n : ℝ)⁻¹ • (Xᵀ *ᵥ y) := by
  funext j
  have hd : (Xᵀ * X) j j = (n : ℝ) := by
    simpa [Matrix.mul_apply, pow_two] using (hX j).2
  simp [GenomicPrediction.marginalEstimate, hd, div_eq_mul_inv, mul_comm]

private lemma ld_psd (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    (PolygenicRiskScore.ldMatrix X).PosSemidef := by
  rw [ld_eq]
  have hg : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact hg.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma estimator_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ)
    (hX : LDScore.IsStandardized X) (β : Fin m → ℝ)
    (ε : Ω → EuclideanSpace ℝ (Fin n)) (hε : Measurable ε)
    (hlε : P.map ε = multivariateGaussian 0 1) :
    let B := fun ω => toLp 2 (GenomicPrediction.marginalEstimate X (X *ᵥ β + ofLp (ε ω)))
    let μ := toLp 2 (PolygenicRiskScore.ldMatrix X *ᵥ β)
    Measurable B ∧ P.map B =
      multivariateGaussian μ ((n : ℝ)⁻¹ • PolygenicRiskScore.ldMatrix X) := by
  dsimp only
  let M : Matrix (Fin m) (Fin n) ℝ := (n : ℝ)⁻¹ • Xᵀ
  let μ := toLp 2 (PolygenicRiskScore.ldMatrix X *ᵥ β)
  have heq : (fun ω => toLp 2 (GenomicPrediction.marginalEstimate X
      (X *ᵥ β + ofLp (ε ω)))) = fun ω => μ + toEuclideanLin M (ε ω) := by
    funext ω
    apply WithLp.ofLp_injective
    change GenomicPrediction.marginalEstimate X (X *ᵥ β + ofLp (ε ω)) =
      PolygenicRiskScore.ldMatrix X *ᵥ β + M *ᵥ ofLp (ε ω)
    rw [marginal_eq n m X hX, ld_eq, mulVec_add, mulVec_mulVec, smul_add, smul_mulVec,
      smul_mulVec]
  rw [heq]
  refine ⟨measurable_const.add
    ((MetaMathlibExt.continuous_toEuclideanLin M).measurable.comp hε), ?_⟩
  have hcov : M * (1 : Matrix (Fin n) (Fin n) ℝ) * Mᵀ =
      (n : ℝ)⁻¹ • PolygenicRiskScore.ldMatrix X := by
    simp [M, ld_eq, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
  change P.map ((fun v => μ + v) ∘ toEuclideanLin M ∘ ε) = _
  rw [← Measure.map_map (show Measurable (fun v : EuclideanSpace ℝ (Fin m) => μ + v)
      from measurable_const.add measurable_id)
      ((MetaMathlibExt.continuous_toEuclideanLin M).measurable.comp hε),
    ← Measure.map_map (MetaMathlibExt.continuous_toEuclideanLin M).measurable hε, hlε,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ PosSemidef.one,
    MetaMathlibExt.map_add_multivariateGaussian, map_zero, add_zero, hcov]

private lemma sqrt_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (D : Matrix (Fin m) (Fin m) ℝ) (hD : D.PosSemidef)
    (G : Ω → EuclideanSpace ℝ (Fin m)) (hG : Measurable G)
    (hlG : P.map G = multivariateGaussian 0 1) :
    P.map (fun ω => toEuclideanLin (CFC.sqrt D) (G ω)) = multivariateGaussian 0 D := by
  have hDn : 0 ≤ D := hD.nonneg
  have ht : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (show (CFC.sqrt D).PosSemidef from (CFC.sqrt_nonneg D).posSemidef).isHermitian.eq
  change P.map (toEuclideanLin (CFC.sqrt D) ∘ G) = _
  rw [← Measure.map_map (MetaMathlibExt.continuous_toEuclideanLin _).measurable hG, hlG,
    MetaMathlibExt.map_toEuclideanLin_multivariateGaussian _ _ PosSemidef.one,
    map_zero, mul_one, ht, CFC.sqrt_mul_sqrt_self D hDn]

private lemma pseudo_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ)
    (μ : EuclideanSpace ℝ (Fin m)) (D Dref : Matrix (Fin m) (Fin m) ℝ)
    (hD : D.PosSemidef) (hR : Dref.PosSemidef)
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (hB : Measurable B) (hG : Measurable G)
    (hind : IndepFun B G P) (hlB : P.map B = multivariateGaussian μ (n⁻¹ • D))
    (hlG : P.map G = multivariateGaussian 0 1) (a b : EuclideanSpace ℝ (Fin m)) :
    cov[fun ω => ⟪a, pseudoTrain B G Dref n τ ω - μ⟫,
      fun ω => ⟪b, pseudoTune B G Dref n τ ω - μ⟫; P] =
      ofLp a ⬝ᵥ ((n⁻¹ • (D - Dref)) *ᵥ ofLp b) := by
  let Z := fun ω => toEuclideanLin (CFC.sqrt Dref) (G ω)
  have hZ : Measurable Z := (MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp hG
  have hlZ := sqrt_law P m Dref hR G hG hlG
  have hi : IndepFun B Z P := hind.comp measurable_id
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable
  let r := Real.sqrt (tuneSize n τ / (trainSize n τ * n))
  let s := Real.sqrt (trainSize n τ / (tuneSize n τ * n))
  have hg := mix_gaussian P m B Z (gaussian_of_law P m B hB μ (n⁻¹ • D) hlB)
    (gaussian_of_law P m Z hZ 0 Dref hlZ) hi r (-s)
  have hprod : r * s = n⁻¹ := (coefficients n τ hn hτ).2.2
  change cov[fun ω => ⟪a, B ω + r • Z ω - μ⟫,
    fun ω => ⟪b, B ω - s • Z ω - μ⟫; P] = _
  have hcenterF (ω : Ω) : ⟪a, B ω + r • Z ω - μ⟫ =
      ⟪a, B ω + r • Z ω⟫ - ⟪a, μ⟫ := inner_sub_right _ _ _
  have hcenterH (ω : Ω) : ⟪b, B ω - s • Z ω - μ⟫ =
      ⟪b, B ω - s • Z ω⟫ - ⟪b, μ⟫ := inner_sub_right _ _ _
  simp_rw [hcenterF, hcenterH]
  have hia : Integrable (fun ω => ⟪a, B ω + r • Z ω⟫) P := hg.fst.integrable.const_inner a
  have hib : Integrable (fun ω => ⟪b, B ω - s • Z ω⟫) P := by
    simpa only [sub_eq_add_neg, neg_smul] using
      (show Integrable (fun ω => ⟪b, B ω + (-s) • Z ω⟫) P from hg.snd.integrable.const_inner b)
  rw [covariance_sub_const_left hia, covariance_sub_const_right hib]
  simp_rw [sub_eq_add_neg, ← neg_smul]
  rw [mix_covariance P m μ 0 (n⁻¹ • D) Dref
    (hD.smul (inv_nonneg.mpr hn.le)) hR B Z hB hZ hi hlB hlZ,
    mul_neg, hprod, neg_smul]
  simp only [smul_add, smul_neg]

private lemma pseudo_result {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ)
    (μ : EuclideanSpace ℝ (Fin m)) (D : Matrix (Fin m) (Fin m) ℝ) (hD : D.PosSemidef)
    (B G : Ω → EuclideanSpace ℝ (Fin m)) (hB : Measurable B) (hG : Measurable G)
    (hind : IndepFun B G P) (hlB : P.map B = multivariateGaussian μ (n⁻¹ • D))
    (hlG : P.map G = multivariateGaussian 0 1) :
    IndepFun (pseudoTrain B G D n τ) (pseudoTune B G D n τ) P ∧
    P.map (pseudoTrain B G D n τ) = multivariateGaussian μ ((trainSize n τ)⁻¹ • D) ∧
    P.map (pseudoTune B G D n τ) = multivariateGaussian μ ((tuneSize n τ)⁻¹ • D) ∧
    (∀ a b : EuclideanSpace ℝ (Fin m),
      cov[fun ω => ⟪a, pseudoTrain B G D n τ ω - μ⟫,
        fun ω => ⟪b, pseudoTune B G D n τ ω - μ⟫; P] = 0) ∧
    (∀ Dref : Matrix (Fin m) (Fin m) ℝ, Dref.PosSemidef →
      ∀ a b : EuclideanSpace ℝ (Fin m),
        cov[fun ω => ⟪a, pseudoTrain B G Dref n τ ω - μ⟫,
          fun ω => ⟪b, pseudoTune B G Dref n τ ω - μ⟫; P] =
          ofLp a ⬝ᵥ ((n⁻¹ • (D - Dref)) *ᵥ ofLp b)) := by
  let Z := fun ω => toEuclideanLin (CFC.sqrt D) (G ω)
  have hZ : Measurable Z := (MetaMathlibExt.continuous_toEuclideanLin _).measurable.comp hG
  have hlZ := sqrt_law P m D hD G hG hlG
  have hi : IndepFun B Z P := hind.comp measurable_id
    (MetaMathlibExt.continuous_toEuclideanLin _).measurable
  let r := Real.sqrt (tuneSize n τ / (trainSize n τ * n))
  let s := Real.sqrt (trainSize n τ / (tuneSize n τ * n))
  obtain ⟨hr, hs, hprod⟩ := coefficients n τ hn hτ
  have hS := hD.smul (inv_nonneg.mpr hn.le)
  have hg := mix_gaussian P m B Z (gaussian_of_law P m B hB μ (n⁻¹ • D) hlB)
    (gaussian_of_law P m Z hZ 0 D hlZ) hi r (-s)
  have hcross := hg.indepFun_of_covariance_inner (fun a b => by
    rw [mix_covariance P m μ 0 (n⁻¹ • D) D hS hD B Z hB hZ hi hlB hlZ,
      mul_neg, hprod, neg_smul, add_neg_cancel, zero_mulVec, dotProduct_zero])
  refine ⟨?_, ?_, ?_, ?_, fun Dref hR a b =>
    pseudo_covariance P m n τ hn hτ μ D Dref hD hR B G hB hG hind hlB hlG a b⟩
  · change IndepFun (fun ω => B ω + r • Z ω) (fun ω => B ω - s • Z ω) P
    simpa only [sub_eq_add_neg, neg_smul] using hcross
  · have hl := mix_law P m μ 0 (n⁻¹ • D) D hS hD B Z hB hZ hi hlB hlZ r
    have hr' : n⁻¹ + r ^ 2 = (trainSize n τ)⁻¹ := hr
    change P.map (fun ω => B ω + r • Z ω) = _
    simpa only [smul_zero, add_zero, ← add_smul, hr'] using hl
  · have hl := mix_law P m μ 0 (n⁻¹ • D) D hS hD B Z hB hZ hi hlB hlZ (-s)
    have hs' : n⁻¹ + s ^ 2 = (tuneSize n τ)⁻¹ := hs
    change P.map (fun ω => B ω - s • Z ω) = _
    simpa only [smul_zero, add_zero, neg_sq, ← add_smul, hs',
      sub_eq_add_neg, neg_smul] using hl
  · intro a b
    simpa using pseudo_covariance P m n τ hn hτ μ D D hD hD B G hB hG hind hlB hlG a b

/-- **Gaussian data fission and pseudo-GWAS subsampling.** Independent Gaussian vectors
`V ~ N(μ, Σ)` and `Z ~ N(0, Σ)` give independent `V + τ Z ~ N(μ, (1 + τ²) Σ)` and
`V - τ⁻¹ Z ~ N(μ, (1 + τ⁻²) Σ)` for `τ > 0`.

For fixed column-standardized genotypes `X`, fixed effects `β`, and measurable Gaussian
noise `ε ~ N(0, I)`, set `y = X β + ε`. The existing single-marker least-squares estimate
`GenomicPrediction.marginalEstimate X y` equals `Xᵀ y / n` and has law `N(D β, D / n)`, where
`D = Xᵀ X / n` is `PolygenicRiskScore.ldMatrix X`. On the product extension with a standard
Gaussian measure, `Bext` lifts these estimates and the second coordinate `G` supplies an
independent draw. `pseudoTrain` and `pseudoTune` using `D` are independent with laws
`N(D β, D / nTrain)` and `N(D β, D / nTune)`, where `nTrain = trainSize n τ = n / (1 + τ²)` and
`nTune = tuneSize n τ = n τ² / (1 + τ²)`. The effective sizes are positive real numbers, sum to
`n`, and satisfy `τ² = nTune / nTrain`; no individual partition is asserted.

Replacing `D` by positive semidefinite reference LD `Dref` in the perturbations changes
residual cross-covariance from zero to `(D - Dref) / n`. This is stated for every pair of
linear functionals, as in `MetaMathlibExt.covariance_inner_of_map_eq`. It quantifies shared
noise without asserting a universal property of a tuning algorithm.

Finite Euclidean dimensions, a probability measure, measurability, positive sample count,
and positive semidefinite covariance matrices express the Gaussian model; singular
covariance matrices are allowed.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Step 1, Theorem 1 and ideal/practical
pseudo-GWAS subsampling. https://doi.org/10.1038/s41588-026-02637-4. -/
public theorem gaussian_data_fission {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    (∀ (μ : EuclideanSpace ℝ (Fin m)) (S : Matrix (Fin m) (Fin m) ℝ),
      S.PosSemidef →
      ∀ (V Z : Ω → EuclideanSpace ℝ (Fin m)),
        Measurable V → Measurable Z → IndepFun V Z P →
        P.map V = multivariateGaussian μ S →
        P.map Z = multivariateGaussian 0 S →
        let F := fun ω => V ω + τ • Z ω
        let H := fun ω => V ω - τ⁻¹ • Z ω
        IndepFun F H P ∧
        P.map F = multivariateGaussian μ ((1 + τ ^ 2) • S) ∧
        P.map H = multivariateGaussian μ ((1 + (τ⁻¹) ^ 2) • S)) ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (X : Matrix (Fin n) (Fin m) ℝ), LDScore.IsStandardized X →
      ∀ (β : Fin m → ℝ) (ε : Ω → EuclideanSpace ℝ (Fin n)),
        Measurable ε → P.map ε = multivariateGaussian 0 1 →
        let D := PolygenicRiskScore.ldMatrix X
        let y := fun ω => X *ᵥ β + ofLp (ε ω)
        let B := fun ω => toLp 2 (GenomicPrediction.marginalEstimate X (y ω))
        let μ := toLp 2 (D *ᵥ β)
        (∀ ω, ofLp (B ω) = (n : ℝ)⁻¹ • (Xᵀ *ᵥ y ω)) ∧
        P.map B = multivariateGaussian μ ((n : ℝ)⁻¹ • D) ∧
        0 < trainSize n τ ∧ 0 < tuneSize n τ ∧
        trainSize n τ + tuneSize n τ = n ∧
        τ ^ 2 = tuneSize n τ / trainSize n τ ∧
        (let Q := P.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1)
         let Bext := fun ω : Ω × EuclideanSpace ℝ (Fin m) => B ω.1
         let G := fun ω : Ω × EuclideanSpace ℝ (Fin m) => ω.2
         let Btrain := pseudoTrain Bext G D n τ
         let Btune := pseudoTune Bext G D n τ
         Q.map Bext = P.map B ∧
         Q.map G = multivariateGaussian 0 1 ∧ IndepFun Bext G Q ∧
         IndepFun Btrain Btune Q ∧
         Q.map Btrain = multivariateGaussian μ ((trainSize n τ)⁻¹ • D) ∧
         Q.map Btune = multivariateGaussian μ ((tuneSize n τ)⁻¹ • D) ∧
         (∀ a b : EuclideanSpace ℝ (Fin m),
           cov[fun ω => ⟪a, Btrain ω - μ⟫, fun ω => ⟪b, Btune ω - μ⟫; Q] = 0) ∧
         (∀ Dref : Matrix (Fin m) (Fin m) ℝ, Dref.PosSemidef →
           ∀ a b : EuclideanSpace ℝ (Fin m),
             cov[fun ω => ⟪a, pseudoTrain Bext G Dref n τ ω - μ⟫,
               fun ω => ⟪b, pseudoTune Bext G Dref n τ ω - μ⟫; Q] =
               ofLp a ⬝ᵥ (((n : ℝ)⁻¹ • (D - Dref)) *ᵥ ofLp b))))
    := by
  constructor
  · intro μ S hS V Z hV hZ hind hlV hlZ
    exact fission P m τ hτ μ S hS V Z hV hZ hind hlV hlZ
  · intro n hn X hX β ε hε hlε
    let D := PolygenicRiskScore.ldMatrix X
    let y := fun ω => X *ᵥ β + ofLp (ε ω)
    let B := fun ω => toLp 2 (GenomicPrediction.marginalEstimate X (y ω))
    let μ := toLp 2 (D *ᵥ β)
    obtain ⟨hB, hlB⟩ := estimator_law P n m X hX β ε hε hlε
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨htr, htu, hsum, hratio⟩ := sizes n τ hn' hτ
    refine ⟨fun ω => marginal_eq n m X hX (y ω), hlB, htr, htu, hsum, hratio, ?_⟩
    let Q := P.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1)
    let Bext := fun ω : Ω × EuclideanSpace ℝ (Fin m) => B ω.1
    let G := fun ω : Ω × EuclideanSpace ℝ (Fin m) => ω.2
    have hfirst : Q.map Bext = P.map B := by
      change Q.map (B ∘ Prod.fst) = P.map B
      rw [← Measure.map_map (show Measurable B from hB) measurable_fst, Measure.map_fst_prod]
      simp
    have hsecond : Q.map G = multivariateGaussian 0 1 := by
      change (P.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) 1)).map
        Prod.snd = _
      rw [Measure.map_snd_prod]
      simp
    have hind : IndepFun Bext G Q := indepFun_prod hB measurable_id
    refine ⟨hfirst, hsecond, hind, ?_⟩
    exact pseudo_result Q m n τ hn' hτ μ D (ld_psd n m X) Bext G
      (hB.comp measurable_fst) measurable_snd hind (hfirst.trans hlB) hsecond

end WantedExt.Biology.GaussianDataFissionWanted
