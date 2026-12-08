/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.Measurement.FactorAnalysis
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Probability.Distributions.Gaussian.Fernique
import MathlibExt.Probability.Statistics.Slutsky
import MathlibExt.Probability.Distributions.CochranTheorem

/-!
# Genomic SEM factor model and SNP tests

LD-score summaries, chromosome-split model fitting, and generalized weighted-least-squares SNP
comparisons, with the factor-model covariance identity and asymptotic SNP test statements.

Source: A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across
14 psychiatric disorders", Nature (2025), Methods, "Genomic SEM": "Genome-wide models" and
"Multivariate GWAS", https://doi.org/10.1038/s41586-025-09820-3.
-/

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

private theorem weighted_pair_comm {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ)
    (hW : W.IsHermitian) (x y : Fin p → ℝ) : x ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (W *ᵥ x) := by
  simpa using hW.star_dotProduct_mulVec_comm x y

private theorem weighted_residual_expand {p : ℕ} (W : Matrix (Fin p) (Fin p) ℝ)
    (hW : W.IsHermitian) (x l : Fin p → ℝ) (β : ℝ) :
    (x - β • l) ⬝ᵥ (W *ᵥ (x - β • l)) =
      x ⬝ᵥ (W *ᵥ x) - 2 * β * (l ⬝ᵥ (W *ᵥ x)) + β ^ 2 * (l ⬝ᵥ (W *ᵥ l)) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    weighted_pair_comm W hW x l]
  simp only [dotProduct_smul, smul_eq_mul]
  ring

private theorem common_coefficient {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (hl : l ≠ 0) (J : SNPFit p m Ω P l) (j : Fin m) (n : ℕ) (ω : Ω) :
    J.factorEffect j n ω = (l ⬝ᵥ ((J.samplingCovariance j)⁻¹ *ᵥ J.marginalEffect j n ω)) /
      (l ⬝ᵥ ((J.samplingCovariance j)⁻¹ *ᵥ l)) := by
  let W := (J.samplingCovariance j)⁻¹
  let a := l ⬝ᵥ (W *ᵥ l)
  let b := l ⬝ᵥ (W *ᵥ J.marginalEffect j n ω)
  have ha : 0 < a := by simpa [a] using (J.positiveDefinite j).inv.dotProduct_mulVec_pos hl
  let Q : ℝ → ℝ := fun β =>
    (J.marginalEffect j n ω - β • l) ⬝ᵥ (W *ᵥ (J.marginalEffect j n ω - β • l))
  have hmin : Q (J.factorEffect j n ω) ≤ Q (b / a) :=
    J.commonFit j n ω (Set.mem_univ (b / a))
  have hdiff : Q (J.factorEffect j n ω) - Q (b / a) =
      a * (J.factorEffect j n ω - b / a) ^ 2 := by
    dsimp only [Q]
    rw [weighted_residual_expand W (J.positiveDefinite j).inv.isHermitian,
      weighted_residual_expand W (J.positiveDefinite j).inv.isHermitian]
    change _ - 2 * J.factorEffect j n ω * b + J.factorEffect j n ω ^ 2 * a -
      (_ - 2 * (b / a) * b + (b / a) ^ 2 * a) = _
    field_simp [ha.ne']
    ring
  have hzero : a * (J.factorEffect j n ω - b / a) ^ 2 = 0 :=
    le_antisymm (hdiff ▸ sub_nonpos.mpr hmin) (mul_nonneg ha.le (sq_nonneg _))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne'))

private theorem qSNP_eq_residual {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (J : SNPFit p m Ω P l) (j : Fin m) (n : ℕ) (ω : Ω) :
    qSNP J j n ω = (n : ℝ) *
      ((J.marginalEffect j n ω - J.factorEffect j n ω • l) ⬝ᵥ
        ((J.samplingCovariance j)⁻¹ *ᵥ
          (J.marginalEffect j n ω - J.factorEffect j n ω • l))) := by
  rw [qSNP, J.commonStatistic, J.independentStatistic]
  ring

private theorem one_indicator_qSNP {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin 1 → ℝ}
    (hl : l ≠ 0) (J : SNPFit 1 m Ω P l) (j : Fin m) (n : ℕ) (ω : Ω) :
    qSNP J j n ω = 0 := by
  have hl0 : l 0 ≠ 0 := by
    intro h
    apply hl
    funext i
    simpa only [Fin.fin_one_eq_zero i, Pi.zero_apply] using h
  have hx : J.marginalEffect j n ω - (J.marginalEffect j n ω 0 / l 0) • l = 0 := by
    funext i
    simp only [Fin.fin_one_eq_zero i, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [div_mul_cancel₀ _ hl0, sub_self]
  have hmin := J.commonFit j n ω (Set.mem_univ (J.marginalEffect j n ω 0 / l 0))
  change _ ≤ (J.marginalEffect j n ω - (J.marginalEffect j n ω 0 / l 0) • l) ⬝ᵥ
    ((J.samplingCovariance j)⁻¹ *ᵥ
      (J.marginalEffect j n ω - (J.marginalEffect j n ω 0 / l 0) • l)) at hmin
  rw [hx, zero_dotProduct] at hmin
  have hnonneg := (J.positiveDefinite j).inv.posSemidef.dotProduct_mulVec_nonneg
    (J.marginalEffect j n ω - J.factorEffect j n ω • l)
  have hzero := le_antisymm hmin (by simpa using hnonneg)
  dsimp only at hzero
  rw [qSNP_eq_residual, hzero, mul_zero]

private theorem one_indicator_null {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin 1 → ℝ}
    (hl : l ≠ 0) (J : SNPFit 1 m Ω P l) (j : Fin m) :
    TendstoInDistribution (fun n ω => qSNP J j n ω) atTop id (fun _ => P)
      (chiSquareNull 0) := by
  have heq : (fun n ω => qSNP J j n ω) = fun (_ : ℕ) (_ : Ω) => (0 : ℝ) := by
    funext n ω
    exact one_indicator_qSNP hl J j n ω
  rw [heq]
  refine ⟨fun _ => measurable_const.aemeasurable, measurable_id.aemeasurable, ?_⟩
  simp only [Measure.map_const, measure_univ, one_smul, Measure.map_id]
  exact tendsto_const_nhds

private theorem weighted_score_law {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (l : Fin p → ℝ) (hl : l ≠ 0) :
    (multivariateGaussian 0 V).map
      (fun x => (l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x)) /
        Real.sqrt (l ⬝ᵥ (V⁻¹ *ᵥ l))) = gaussianReal 0 1 := by
  let u := V⁻¹ *ᵥ l
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 u
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ v
  let a := l ⬝ᵥ (V⁻¹ *ᵥ l)
  have ha : 0 < a := by simpa [a] using hV.inv.dotProduct_mulVec_pos hl
  have hVu : V *ᵥ u = l := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit), Matrix.one_mulVec]
  have hLu : (fun x => l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x)) = L := by
    funext x
    rw [weighted_pair_comm _ hV.inv.isHermitian, dotProduct_comm]
    simp [L, v, u, PiLp.inner_apply, dotProduct, mul_comm]
  have hm : (multivariateGaussian 0 V)[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  have hv : Var[L; multivariateGaussian 0 V] = a := by
    change Var[fun x => @inner ℝ _ _ v x; multivariateGaussian 0 V] = a
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hV.posSemidef]
    change u ⬝ᵥ (V *ᵥ u) = a
    rw [hVu, dotProduct_comm]
  have hmap : (multivariateGaussian 0 V).map L = gaussianReal 0 a.toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, hm, hv]
  change (multivariateGaussian 0 V).map ((fun x : ℝ => x / Real.sqrt a) ∘
    (fun x => l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x))) = _
  rw [hLu]
  rw [← Measure.map_map (by fun_prop) L.continuous.measurable, hmap,
    gaussianReal_map_div_const]
  simp only [zero_div, Real.sq_sqrt ha.le]
  congr 1
  apply NNReal.eq
  simp [Real.coe_toNNReal _ ha.le, ha.ne']

private theorem wald_null {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (hl : l ≠ 0) (J : SNPFit p m Ω P l) (j : Fin m)
    (hnull : J.trueMarginalEffect j = J.trueFactorEffect j • l)
    (hzero : J.trueFactorEffect j = 0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (n : ℝ) * J.factorEffect j n ω ^ 2 *
        (l ⬝ᵥ ((J.samplingCovariance j)⁻¹ *ᵥ l)))
      atTop id (fun _ => P) (chiSquareNull 1) := by
  let V := J.samplingCovariance j
  let a := l ⬝ᵥ (V⁻¹ *ᵥ l)
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun x =>
    ((l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x)) / Real.sqrt a) ^ 2
  have ha : 0 < a := by simpa [a] using (J.positiveDefinite j).inv.dotProduct_mulVec_pos hl
  have hg : Continuous g := by fun_prop
  have hmap : HasLaw g (chiSquareMeasure 1) (multivariateGaussian 0 V) := by
    refine ⟨hg.measurable.aemeasurable, ?_⟩
    change (multivariateGaussian 0 V).map ((fun x : ℝ => x ^ 2) ∘
      (fun x => (l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x)) / Real.sqrt a)) = _
    rw [← Measure.map_map (by fun_prop) (by apply Continuous.measurable; fun_prop),
      weighted_score_law V (J.positiveDefinite j) l hl, gaussianReal_map_sq]
  have hid : HasLaw id (chiSquareMeasure 1) (chiSquareNull 1) := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    simp [chiSquareNull]
  have h := ((J.samplingAsymptotics j).continuous_comp hg).congr_hasLaw hmap hid
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  simp only [Function.comp_apply, g, WithLp.equiv_apply, WithLp.equiv_symm_apply,
    hnull, hzero, zero_smul, sub_zero, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [common_coefficient hl J j n ω]
  change (Real.sqrt (n : ℝ) * _ / Real.sqrt a) ^ 2 = (n : ℝ) * (_ / a) ^ 2 * a
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt ha.le]
  ring

private noncomputable def residualMap {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (l : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 _).symm ((WithLp.equiv 2 _) x -
    ((l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x)) / (l ⬝ᵥ (V⁻¹ *ᵥ l))) • l)

private theorem residualMap_continuous {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (l : Fin p → ℝ) : Continuous (residualMap V l) := by
  unfold residualMap
  change Continuous (fun x : EuclideanSpace ℝ (Fin p) => WithLp.toLp 2
    (x.ofLp - ((l ⬝ᵥ (V⁻¹ *ᵥ x.ofLp)) / (l ⬝ᵥ (V⁻¹ *ᵥ l))) • l))
  fun_prop

private theorem marginal_consistent {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (J : SNPFit p m Ω P l) (j : Fin m) :
    TendstoInMeasure P
      (fun n ω => (WithLp.equiv 2 _).symm (J.marginalEffect j n ω)) atTop
      (fun _ => (WithLp.equiv 2 _).symm (J.trueMarginalEffect j)) := by
  have hn : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hscale : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt (n : ℝ))⁻¹)
      atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => hn)
  have h := (J.samplingAsymptotics j).smul_of_tendstoInMeasure_const hscale
    (fun _ => measurable_const.aemeasurable)
  simp only [zero_smul] at h
  have herr := tendstoInMeasure_of_tendstoInDistribution_const h
  have herr' : TendstoInMeasure P
      (fun n ω => (WithLp.equiv 2 _).symm (J.marginalEffect j n ω - J.trueMarginalEffect j))
      atTop (fun _ => (0 : EuclideanSpace ℝ (Fin p))) := by
    apply herr.congr' _ (ae_of_all _ fun _ => rfl)
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ae_of_all
    intro ω
    ext i
    change (Real.sqrt (n : ℝ))⁻¹ *
      (Real.sqrt (n : ℝ) * (J.marginalEffect j n ω - J.trueMarginalEffect j) i) =
      (J.marginalEffect j n ω - J.trueMarginalEffect j) i
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)), one_mul]
  have hsum := herr'.comp_const_of_continuousAt
    (f := fun x : EuclideanSpace ℝ (Fin p) =>
      x + (WithLp.equiv 2 _).symm (J.trueMarginalEffect j))
    (continuous_id.add continuous_const).continuousAt
  simpa only [WithLp.equiv_symm_apply, WithLp.toLp_sub, sub_add_cancel, zero_add] using hsum

private theorem alternative_consistent {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (hl : l ≠ 0) (J : SNPFit p m Ω P l) (j : Fin m)
    (halt : ¬ ∃ β : ℝ, J.trueMarginalEffect j = β • l) (threshold : ℝ) :
    Tendsto (fun n => P.real {ω | flagsHeterogeneity J j n ω threshold}) atTop (𝓝 1) := by
  let V := J.samplingCovariance j
  let r := residualMap V l
  let t := (WithLp.equiv 2 _).symm (J.trueMarginalEffect j)
  let H : EuclideanSpace ℝ (Fin p) → ℝ := fun x =>
    (WithLp.equiv 2 _) (r x) ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) (r x))
  have hH : Continuous H := by
    dsimp only [H, r]
    have hr := residualMap_continuous V l
    fun_prop
  have hrne : (WithLp.equiv 2 _) (r t) ≠ 0 := by
    intro hz
    apply halt
    refine ⟨(l ⬝ᵥ (V⁻¹ *ᵥ J.trueMarginalEffect j)) / (l ⬝ᵥ (V⁻¹ *ᵥ l)), ?_⟩
    exact sub_eq_zero.mp hz
  have hpos : 0 < H t := by
    simpa [H, V] using (J.positiveDefinite j).inv.dotProduct_mulVec_pos hrne
  have hconv := (marginal_consistent J j).comp_const_of_continuousAt hH.continuousAt
  have hbad := (tendstoInMeasure_iff_measureReal_dist.mp hconv) (H t / 2) (by positivity)
  have hnt : ∀ᶠ n : ℕ in atTop, threshold < (n : ℝ) * (H t / 2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < H t / 2)).eventually
      (eventually_gt_atTop threshold)
  have hbound : ∀ᶠ n : ℕ in atTop,
      P.real {ω | ¬ flagsHeterogeneity J j n ω threshold} ≤
        P.real {ω | H t / 2 ≤
          dist (H ((WithLp.equiv 2 _).symm (J.marginalEffect j n ω))) (H t)} := by
    filter_upwards [hnt] with n hn
    apply measureReal_mono _ (measure_ne_top P _)
    intro ω hω
    by_contra hdist
    have hnear : H t / 2 < H ((WithLp.equiv 2 _).symm (J.marginalEffect j n ω)) := by
      simp only [Set.mem_ofPred_eq, not_le, Real.dist_eq] at hdist
      have := (abs_lt.mp hdist).1
      linarith
    have hstat : qSNP J j n ω = (n : ℝ) *
        H ((WithLp.equiv 2 _).symm (J.marginalEffect j n ω)) := by
      rw [qSNP_eq_residual, common_coefficient hl J j n ω]
      rfl
    apply hω
    change threshold < qSNP J j n ω
    rw [hstat]
    exact hn.trans_le (mul_le_mul_of_nonneg_left hnear.le (Nat.cast_nonneg n))
  have hnot : Tendsto (fun n => P.real {ω | ¬ flagsHeterogeneity J j n ω threshold})
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound hbad
  have hmeas : ∀ n, MeasurableSet {ω | flagsHeterogeneity J j n ω threshold} := by
    intro n
    exact measurableSet_lt measurable_const
      ((J.commonMeasurable j n).sub (J.independentMeasurable j n))
  have heq : ∀ n, P.real {ω | flagsHeterogeneity J j n ω threshold} =
      1 - P.real {ω | ¬ flagsHeterogeneity J j n ω threshold} := by
    intro n
    have hc := probReal_add_probReal_compl (μ := P) (hmeas n)
    simp only [Set.compl_ofPred] at hc
    linarith
  simp_rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds.sub hnot

open scoped MatrixOrder in
private theorem sqrt_inverse_covariance {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) :
    let C := CFC.sqrt V⁻¹
    Cᵀ = C ∧ C * C = V⁻¹ ∧ C * V * Cᵀ = 1 := by
  have hCT : (CFC.sqrt V⁻¹)ᵀ = CFC.sqrt V⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg V⁻¹).isSelfAdjoint.isHermitian.eq
  have hCC : CFC.sqrt V⁻¹ * CFC.sqrt V⁻¹ = V⁻¹ :=
    CFC.sqrt_mul_sqrt_self V⁻¹ hV.inv.posSemidef.nonneg
  refine ⟨hCT, hCC, ?_⟩
  let B := CFC.sqrt V
  have hBB : B * B = V := CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg
  have hB : IsUnit B.det := by
    dsimp only [B]
    rw [hV.posSemidef.det_sqrt]
    apply isUnit_iff_ne_zero.mpr
    simpa only [RCLike.sqrt_real] using (Real.sqrt_pos.mpr hV.det_pos).ne'
  rw [hCT, ← hV.posSemidef.inv_sqrt]
  change B⁻¹ * V * B⁻¹ = 1
  calc
    B⁻¹ * V * B⁻¹ = B⁻¹ * (B * B) * B⁻¹ := by rw [hBB]
    _ = (B⁻¹ * B) * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul B hB, Matrix.mul_nonsing_inv B hB, Matrix.one_mul]

private theorem dotProduct_whiten {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ)
    (hCT : Cᵀ = C) (x y : Fin p → ℝ) :
    (C *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ ((C * C) *ᵥ y) := by
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hCT, Matrix.mulVec_mulVec]

open scoped MatrixOrder in
private theorem residual_gaussian_law {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (l : Fin p → ℝ) (hl : l ≠ 0) (hp : 1 < p) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin p) =>
      (WithLp.equiv 2 _) (residualMap V l x) ⬝ᵥ
        (V⁻¹ *ᵥ (WithLp.equiv 2 _) (residualMap V l x)))
      (chiSquareMeasure (p - 1)) (multivariateGaussian 0 V) := by
  let C := CFC.sqrt V⁻¹
  let u : EuclideanSpace ℝ (Fin p) := (WithLp.equiv 2 _).symm (C *ᵥ l)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := (ℝ ∙ u)ᗮ
  obtain ⟨hCT, hCC, hCVC⟩ := sqrt_inverse_covariance V hV
  have ha : 0 < l ⬝ᵥ (V⁻¹ *ᵥ l) := by simpa using hV.inv.dotProduct_mulVec_pos hl
  have hnorm : ‖u‖ ^ 2 = l ⬝ᵥ (V⁻¹ *ᵥ l) := by
    rw [← real_inner_self_eq_norm_sq]
    change (C *ᵥ l) ⬝ᵥ (C *ᵥ l) = _
    rw [dotProduct_whiten C hCT, hCC]
  have hu : u ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm
    exact ha.ne' hnorm.symm
  have hrank : Module.finrank ℝ K = p - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton hu] at h
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := by simp
    rw [hdim] at h
    change 1 + Module.finrank ℝ K = p at h
    omega
  have hproj : ∀ x : EuclideanSpace ℝ (Fin p),
      K.starProjection (Matrix.toEuclideanLin C x) =
        (WithLp.equiv 2 _).symm (C *ᵥ (WithLp.equiv 2 _) (residualMap V l x)) := by
    intro x
    have hs := Submodule.starProjection_add_starProjection_orthogonal
      (K := ℝ ∙ u) (Matrix.toEuclideanLin C x)
    rw [Submodule.starProjection_singleton, hnorm] at hs
    have hpair : @inner ℝ _ _ u (Matrix.toEuclideanLin C x) =
        l ⬝ᵥ (V⁻¹ *ᵥ (WithLp.equiv 2 _) x) := by
      have hpair := dotProduct_whiten C hCT l ((WithLp.equiv 2 _) x)
      rw [hCC] at hpair
      simpa [u, PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply, mul_comm] using hpair
    rw [hpair] at hs
    have heq := eq_sub_of_add_eq' hs
    rw [heq]
    ext i
    simp [residualMap, u, Matrix.toLpLin_apply, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hq : ∀ x : EuclideanSpace ℝ (Fin p),
      (WithLp.equiv 2 _) (residualMap V l x) ⬝ᵥ
        (V⁻¹ *ᵥ (WithLp.equiv 2 _) (residualMap V l x)) =
        ‖K.starProjection (Matrix.toEuclideanLin C x)‖ ^ 2 := by
    intro x
    rw [hproj, ← real_inner_self_eq_norm_sq]
    change _ = (C *ᵥ (WithLp.equiv 2 _) (residualMap V l x)) ⬝ᵥ
      (C *ᵥ (WithLp.equiv 2 _) (residualMap V l x))
    rw [dotProduct_whiten C hCT, hCC]
  refine ⟨?_, ?_⟩
  · apply Continuous.aemeasurable
    have hr := residualMap_continuous V l
    fun_prop
  · simp_rw [hq]
    change (multivariateGaussian 0 V).map
      ((fun y => ‖K.starProjection y‖ ^ 2) ∘ Matrix.toEuclideanLin C) = _
    rw [← Measure.map_map (by fun_prop) (MetaMathlibExt.continuous_toEuclideanLin C).measurable,
      MetaMathlibExt.map_toEuclideanLin_multivariateGaussian C 0 hV.posSemidef,
      map_zero, hCVC, multivariateGaussian_zero_one,
      stdGaussian_map_norm_sq_starProjection K (by omega), hrank]

private theorem heterogeneity_null {p m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Fin p → ℝ}
    (hl : l ≠ 0) (J : SNPFit p m Ω P l) (j : Fin m) (hp : 1 < p)
    (hnull : J.trueMarginalEffect j = J.trueFactorEffect j • l) :
    TendstoInDistribution (fun n ω => qSNP J j n ω) atTop id (fun _ => P)
      (chiSquareNull (p - 1)) := by
  let V := J.samplingCovariance j
  let a := l ⬝ᵥ (V⁻¹ *ᵥ l)
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun x =>
    (WithLp.equiv 2 _) (residualMap V l x) ⬝ᵥ
      (V⁻¹ *ᵥ (WithLp.equiv 2 _) (residualMap V l x))
  have hg : Continuous g := by
    dsimp only [g]
    have hr := residualMap_continuous V l
    fun_prop
  have hlaw := residual_gaussian_law V (J.positiveDefinite j) l hl hp
  have hid : HasLaw id (chiSquareMeasure (p - 1)) (chiSquareNull (p - 1)) := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    simp [chiSquareNull, Nat.sub_ne_zero_of_lt hp]
  have h := ((J.samplingAsymptotics j).continuous_comp hg).congr_hasLaw hlaw hid
  have ha : 0 < a := by simpa [a] using (J.positiveDefinite j).inv.dotProduct_mulVec_pos hl
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  have hb : (l ⬝ᵥ (V⁻¹ *ᵥ (J.marginalEffect j n ω - J.trueFactorEffect j • l))) / a =
      J.factorEffect j n ω - J.trueFactorEffect j := by
    rw [common_coefficient hl J j n ω, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul]
    change (_ - J.trueFactorEffect j * a) / a = _ / a - J.trueFactorEffect j
    field_simp
    ring
  have hr : residualMap V l ((WithLp.equiv 2 _).symm
      (Real.sqrt (n : ℝ) • (J.marginalEffect j n ω - J.trueMarginalEffect j))) =
      (WithLp.equiv 2 _).symm (Real.sqrt (n : ℝ) •
        (J.marginalEffect j n ω - J.factorEffect j n ω • l)) := by
    ext i
    simp only [residualMap, WithLp.equiv_apply, WithLp.equiv_symm_apply, hnull,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc,
      Pi.sub_apply, Pi.smul_apply]
    change Real.sqrt (n : ℝ) * (J.marginalEffect j n ω i - J.trueFactorEffect j * l i) -
      (Real.sqrt (n : ℝ) * ((l ⬝ᵥ (V⁻¹ *ᵥ
        (J.marginalEffect j n ω - J.trueFactorEffect j • l))) / a)) * l i = _
    rw [hb]
    ring
  change g _ = qSNP J j n ω
  rw [qSNP_eq_residual]
  dsimp only [g]
  rw [hr]
  simp only [WithLp.equiv_apply, WithLp.equiv_symm_apply, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]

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
public theorem genomicSEM_factorModel_and_snpTests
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
    := by
  have _hc := hc
  have _hm := hm
  have hcov : (fun i j => covariance (G i) (G j) P) =
      factorModelCov (A.loading A.estimate) (A.factorCovariance A.estimate)
        (diagonal (A.residualVariance A.estimate)) := by
    ext i j
    let X : Fin k → Ω → ℝ := fun i ω => ∑ f, A.loading A.estimate i f * F f ω
    have hX : ∀ i, MemLp (X i) 2 P := fun i =>
      memLp_finsetSum _ (fun f _ => (hF f).const_mul _)
    have hObs : covariance (G i) (G j) P = covariance (X i + E i) (X j + E j) P := by
      unfold covariance
      have hi := integral_congr_ae (hG i)
      have hj := integral_congr_ae (hG j)
      apply integral_congr_ae
      filter_upwards [hG i, hG j] with ω hiω hjω
      simp only [hi, hj, hiω, hjω, Pi.add_apply, X]
    have hXX : covariance (X i) (X j) P =
        ∑ f, ∑ g, A.loading A.estimate i f * A.loading A.estimate j g *
          A.factorCovariance A.estimate f g := by
      rw [covariance_fun_sum_fun_sum (fun f => (hF f).const_mul _)
        (fun g => (hF g).const_mul _)]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right, hΦ, mul_assoc]
    have hXE : covariance (X i) (E j) P = 0 := by
      rw [covariance_fun_sum_left (fun f => (hF f).const_mul _) (hE j)]
      simp [covariance_const_mul_left, hcross]
    have hEX : covariance (E i) (X j) P = 0 := by
      rw [covariance_comm, covariance_fun_sum_left (fun f => (hF f).const_mul _) (hE i)]
      simp [covariance_const_mul_left, hcross]
    rw [hObs, covariance_add_left (hX i) (hE i) ((hX j).add (hE j)),
      covariance_add_right (hX i) (hX j) (hE j),
      covariance_add_right (hE i) (hX j) (hE j), hXX, hXE, hEX, hΘ]
    simp only [factorModelCov, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      zero_add, add_zero, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    ring
  refine ⟨hcov, ?_, ?_, ?_, ?_⟩
  · intro r Γ Φ₂ ψ hstructure
    simpa only [← hstructure] using hcov
  · intro j hnull
    by_cases hp : p = 1
    · subst p
      exact one_indicator_null hl J j
    · have hp0 : p ≠ 0 := by
        intro hp0
        subst p
        exact hl (Subsingleton.elim _ _)
      exact heterogeneity_null hl J j (by omega) hnull
  · intro j hnull hzero
    exact wald_null hl J j hnull hzero
  · intro j halt threshold
    exact alternative_consistent hl J j halt threshold

end WantedExt.Biology.GenomicSEMWanted
