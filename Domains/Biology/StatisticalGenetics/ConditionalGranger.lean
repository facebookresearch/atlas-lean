/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate

import MathlibExt.Probability.Statistics.CovarianceMatrix
import MathlibExt.LinearAlgebra.Matrix.FischerDeterminant

/-!
# Conditional Granger causality of differenced series

`WantedExt.Biology.ConditionalGrangerWanted.difference` and
`WantedExt.Biology.ConditionalGrangerWanted.kthDifference` form differenced series.
`WantedExt.Biology.ConditionalGrangerWanted.pastRegressors` and
`WantedExt.Biology.ConditionalGrangerWanted.linearPredictor` describe affine predictions.
`WantedExt.Biology.ConditionalGrangerWanted.IsLeastSquaresFit` specifies population fitting,
and `WantedExt.Biology.ConditionalGrangerWanted.conditionalGranger` is its log determinant ratio.

## Main results

* `WantedExt.Biology.ConditionalGrangerWanted.conditional_granger_properties`: existence of
  both fits, covariance nesting, nonnegativity and the zero criterion, vanishing past-Y
  coefficient sufficiency, and the singleton variance formula.

Source: C. Zou, C. Ladroue, S. Guo and J. Feng, "Identifying interactions in the time and
frequency domains in local and global networks - A Granger Causality Approach",
BMC Bioinformatics 11, 337 (2010), Methods, conditional Granger causality in the time
domain, Eqs. (1)-(6), https://doi.org/10.1186/1471-2105-11-337.
-/

@[expose] public section

namespace WantedExt.Biology.ConditionalGrangerWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- First difference `Δ = 1 - L`, where `L S t = S (t - 1)`, coordinatewise. -/
def difference {Ω ι : Type*} (S : ℤ → ι → Ω → ℝ) : ℤ → ι → Ω → ℝ :=
  fun t i ω => S t i ω - S (t - 1) i ω

/-- The `k`-th difference `Δ^k = (1 - L)^k` of a vector-valued time series: the first
difference applied `k` times; `k = 0` retains the series. -/
def kthDifference {Ω ι : Type*} (k : ℕ) (S : ℤ → ι → Ω → ℝ) : ℤ → ι → Ω → ℝ :=
  difference^[k] S

/-- Regressors at the strictly past times `t - 1, ..., t - p`. -/
def pastRegressors {Ω ι : Type*} (S : ℤ → ι → Ω → ℝ) (p : ℕ) (t : ℤ) :
    (Fin p × ι) → Ω → ℝ :=
  fun a => S (t - (a.1.val : ℤ) - 1) a.2

/-- An affine linear predictor with intercept `b.1` and regressor coefficients `b.2`. -/
noncomputable def linearPredictor {Ω J : Type*} [Fintype J]
    (W : J → Ω → ℝ) (b : ℝ × (J → ℝ)) : Ω → ℝ :=
  fun ω => b.1 + ∑ j, b.2 j * W j ω

/-- Coordinatewise population least squares over all intercepts and regressor coefficients.
For square-integrable responses and regressors this is their affine linear projection. -/
def IsLeastSquaresFit {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (b : ι → ℝ × (J → ℝ)) : Prop :=
  ∀ (i : ι) (c : ℝ × (J → ℝ)),
    (∫ ω, (U i ω - linearPredictor W (b i) ω) ^ 2 ∂μ) ≤
      ∫ ω, (U i ω - linearPredictor W c ω) ^ 2 ∂μ

/-- Conditional Granger causality: the natural logarithm of the determinant ratio of
restricted and full prediction-error covariance matrices. The statistical interpretation
requires nonsingular covariances; real logarithm and division are totalized otherwise. -/
noncomputable def conditionalGranger {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (ε₁ ε₃ : ι → Ω → ℝ) : ℝ :=
  Real.log
    ((Matrix.det fun i j => covariance (ε₁ i) (ε₁ j) μ) /
      (Matrix.det fun i j => covariance (ε₃ i) (ε₃ j) μ))

private theorem predictor_memLp {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : J → Ω → ℝ)
    (hW : ∀ j, MemLp (W j) 2 μ) (b : ℝ × (J → ℝ)) :
    MemLp (linearPredictor W b) 2 μ :=
  (memLp_const b.1).add (memLp_finsetSum _ fun j _ => (hW j).const_mul (b.2 j))

private noncomputable def predictorMap {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : J → Ω → ℝ)
    (hW : ∀ j, MemLp (W j) 2 μ) : (ℝ × (J → ℝ)) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun b := (predictor_memLp μ W hW b).toLp (linearPredictor W b)
  map_add' b c := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with ω
    simp only [linearPredictor, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, Pi.add_apply]
    ring
  map_smul' a b := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with ω
    simp only [linearPredictor, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private theorem inner_toLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hf hg
  simp only [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem loss_eq_norm {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (W : J → Ω → ℝ)
    (hU : MemLp U 2 μ) (hW : ∀ j, MemLp (W j) 2 μ) (b : ℝ × (J → ℝ)) :
    (∫ ω, (U ω - linearPredictor W b ω) ^ 2 ∂μ) =
      ‖hU.toLp U - predictorMap μ W hW b‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change _ = inner ℝ (hU.toLp U - (predictor_memLp μ W hW b).toLp _)
    (hU.toLp U - (predictor_memLp μ W hW b).toLp _)
  rw [← MemLp.toLp_sub, inner_toLp]
  simp only [pow_two, Pi.sub_apply]

private theorem exists_fit {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ) :
    ∃ b : ι → ℝ × (J → ℝ), IsLeastSquaresFit μ U W b := by
  classical
  let A := predictorMap μ W hW
  have hp (i : ι) : ∃ b, A b = A.range.starProjection ((hU i).toLp (U i)) :=
    LinearMap.mem_range.mp (Submodule.starProjection_apply_mem _ _)
  choose b hb using hp
  refine ⟨b, fun i c => ?_⟩
  rw [loss_eq_norm μ _ _ (hU i) hW, loss_eq_norm μ _ _ (hU i) hW]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  change ‖(hU i).toLp (U i) - A (b i)‖ ≤ ‖(hU i).toLp (U i) - A c‖
  rw [hb i, Submodule.starProjection_minimal (U := A.range)]
  exact ciInf_le (show BddBelow (Set.range fun w : A.range =>
    ‖(hU i).toLp (U i) - (w : Lp ℝ 2 μ)‖) from
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩) ⟨A c, ⟨c, rfl⟩⟩

private theorem fit_orthogonal {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ)
    (b : ι → ℝ × (J → ℝ)) (hfit : IsLeastSquaresFit μ U W b) (i : ι)
    (c : ℝ × (J → ℝ)) :
    (∫ ω, (U i ω - linearPredictor W (b i) ω) * linearPredictor W c ω ∂μ) = 0 := by
  let A := predictorMap μ W hW
  have hmin : ‖(hU i).toLp (U i) - A (b i)‖ =
      ⨅ w : A.range, ‖(hU i).toLp (U i) - (w : Lp ℝ 2 μ)‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro w
      obtain ⟨c, hc⟩ := w.property
      rw [← hc]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hf := hfit i c
      rw [loss_eq_norm μ _ _ (hU i) hW, loss_eq_norm μ _ _ (hU i) hW] at hf
      exact hf
    · exact ciInf_le (show BddBelow (Set.range fun w : A.range =>
        ‖(hU i).toLp (U i) - (w : Lp ℝ 2 μ)‖) from
        ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩) ⟨A (b i), ⟨b i, rfl⟩⟩
  have h := (A.range.norm_eq_iInf_iff_inner_eq_zero (show A (b i) ∈ A.range from ⟨b i, rfl⟩)).mp
    hmin (A c) ⟨c, rfl⟩
  change inner ℝ ((hU i).toLp _ - (predictor_memLp μ W hW (b i)).toLp _)
    ((predictor_memLp μ W hW c).toLp _) = 0 at h
  rw [← MemLp.toLp_sub, inner_toLp] at h
  exact h

private theorem fit_mean_zero {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ)
    (b : ι → ℝ × (J → ℝ)) (hfit : IsLeastSquaresFit μ U W b) (i : ι) :
    (∫ ω, U i ω - linearPredictor W (b i) ω ∂μ) = 0 := by
  simpa [linearPredictor] using fit_orthogonal μ U W hU hW b hfit i (1, fun _ => 0)

private theorem fit_covariance_zero {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ)
    (b : ι → ℝ × (J → ℝ)) (hfit : IsLeastSquaresFit μ U W b) (i : ι)
    (c : ℝ × (J → ℝ)) :
    covariance (fun ω => U i ω - linearPredictor W (b i) ω) (linearPredictor W c) μ = 0 := by
  have hε : MemLp (fun ω => U i ω - linearPredictor W (b i) ω) 2 μ :=
    (hU i).sub (predictor_memLp μ W hW (b i))
  rw [covariance_eq_sub hε (predictor_memLp μ W hW c), fit_mean_zero μ U W hU hW b hfit i,
    zero_mul, sub_zero]
  exact fit_orthogonal μ U W hU hW b hfit i c

private theorem fit_predictions_eq {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ) (W : J → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW : ∀ j, MemLp (W j) 2 μ)
    (b c : ι → ℝ × (J → ℝ)) (hb : IsLeastSquaresFit μ U W b)
    (hc : IsLeastSquaresFit μ U W c) (i : ι) :
    linearPredictor W (b i) =ᵐ[μ] linearPredictor W (c i) := by
  let A := predictorMap μ W hW
  have hproj (d : ι → ℝ × (J → ℝ)) (hd : IsLeastSquaresFit μ U W d) :
      A.range.starProjection ((hU i).toLp (U i)) = A (d i) := by
    apply A.range.eq_starProjection_of_mem_of_inner_eq_zero ⟨d i, rfl⟩
    rintro w ⟨e, rfl⟩
    change inner ℝ ((hU i).toLp _ - (predictor_memLp μ W hW (d i)).toLp _)
      ((predictor_memLp μ W hW e).toLp _) = 0
    rw [← MemLp.toLp_sub, inner_toLp]
    exact fit_orthogonal μ U W hU hW d hd i e
  apply ((predictor_memLp μ W hW (b i)).toLp_eq_toLp_iff
    (predictor_memLp μ W hW (c i))).mp
  exact (hproj b hb).symm.trans (hproj c hc)

private def extendCoefficients {ιX ιY ιZ : Type*} (p : ℕ)
    (b : ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ)) :
    ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ) :=
  (b.1, fun a => Sum.elim (fun i => b.2 (a.1, Sum.inl i))
    (Sum.elim (fun _ => 0) (fun j => b.2 (a.1, Sum.inr j))) a.2)

private theorem extend_predictor {Ω ιX ιY ιZ : Type*} [Fintype ιX] [Fintype ιY]
    [Fintype ιZ] (X : ℤ → ιX → Ω → ℝ) (Y : ℤ → ιY → Ω → ℝ)
    (Z : ℤ → ιZ → Ω → ℝ) (p : ℕ) (t : ℤ)
    (b : ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ)) :
    linearPredictor (pastRegressors (fun s => Sum.elim (X s) (Sum.elim (Y s) (Z s))) p t)
      (extendCoefficients p b) =
    linearPredictor (pastRegressors (fun s => Sum.elim (X s) (Z s)) p t) b := by
  funext ω
  simp [linearPredictor, pastRegressors, extendCoefficients,
    Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]

private theorem restrict_predictor {Ω ιX ιY ιZ : Type*} [Fintype ιX] [Fintype ιY]
    [Fintype ιZ] (X : ℤ → ιX → Ω → ℝ) (Y : ℤ → ιY → Ω → ℝ)
    (Z : ℤ → ιZ → Ω → ℝ) (p : ℕ) (t : ℤ)
    (b : ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ))
    (hb : ∀ (l : Fin p) (j : ιY), b.2 (l, Sum.inr (Sum.inl j)) = 0) :
    linearPredictor (pastRegressors (fun s => Sum.elim (X s) (Sum.elim (Y s) (Z s))) p t) b =
    linearPredictor (pastRegressors (fun s => Sum.elim (X s) (Z s)) p t)
      (b.1, fun a => Sum.elim (fun i => b.2 (a.1, Sum.inl i))
        (fun j => b.2 (a.1, Sum.inr (Sum.inr j))) a.2) := by
  funext ω
  simp [linearPredictor, pastRegressors, Fintype.sum_prod_type,
    Fintype.sum_sum_type, hb, Finset.sum_add_distrib]

open Matrix

open scoped MatrixOrder in
private theorem determinant_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hB : B.PosDef) (hgap : (A - B).PosSemidef) :
    B.det ≤ A.det ∧ (A.det = B.det ↔ A = B) := by
  have hA : A.PosDef := by
    simpa only [add_sub_cancel] using hB.add_posSemidef hgap
  refine ⟨Matrix.det_le_det_of_posSemidef_le hB.posSemidef hgap, ?_⟩
  let S := CFC.sqrt (A - B)
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = A - B := CFC.sqrt_mul_sqrt_self _ hgap.nonneg
  let : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  have hschur : A - S * (1 : Matrix ι ι ℝ)⁻¹ * Sᴴ = B := by
    rw [inv_one, Matrix.mul_one, hS.isHermitian, hSS, sub_sub_cancel]
  have hM : (Matrix.fromBlocks A S Sᴴ (1 : Matrix ι ι ℝ)).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ A S Matrix.PosDef.one).mpr (hschur.symm ▸ hB.posSemidef)
  have hdet : (Matrix.fromBlocks A S Sᴴ (1 : Matrix ι ι ℝ)).det = B.det := by
    rw [Matrix.det_fromBlocks₂₂, invOf_one, Matrix.mul_one, hS.isHermitian,
      hSS, sub_sub_cancel, Matrix.det_one, one_mul]
  have heq := Matrix.fischer_det_fromBlocks_eq_iff hA Matrix.PosDef.one hM
  rw [hdet, Matrix.det_one, mul_one, eq_comm] at heq
  constructor
  · intro h
    have hS0 := heq.mp h
    have hAB : A - B = 0 := by simpa only [hS0, Matrix.zero_mul] using hSS.symm
    exact sub_eq_zero.mp hAB
  · rintro rfl
    rfl

private theorem nested_properties {Ω ι J₁ J₃ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype J₁] [Fintype J₃]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ι → Ω → ℝ)
    (W₁ : J₁ → Ω → ℝ) (W₃ : J₃ → Ω → ℝ)
    (hU : ∀ i, MemLp (U i) 2 μ) (hW₁ : ∀ j, MemLp (W₁ j) 2 μ)
    (hW₃ : ∀ j, MemLp (W₃ j) 2 μ)
    (hnest : ∀ c : ℝ × (J₁ → ℝ), ∃ d : ℝ × (J₃ → ℝ),
      linearPredictor W₃ d = linearPredictor W₁ c)
    (b₁ : ι → ℝ × (J₁ → ℝ)) (b₃ : ι → ℝ × (J₃ → ℝ))
    (hfit₁ : IsLeastSquaresFit μ U W₁ b₁) (hfit₃ : IsLeastSquaresFit μ U W₃ b₃) :
    let P₁ := fun i => linearPredictor W₁ (b₁ i)
    let P₃ := fun i => linearPredictor W₃ (b₃ i)
    let ε₁ := fun i ω => U i ω - P₁ i ω
    let ε₃ := fun i ω => U i ω - P₃ i ω
    let Sigma₁ : Matrix ι ι ℝ := fun i j => covariance (ε₁ i) (ε₁ j) μ
    let Sigma₃ : Matrix ι ι ℝ := fun i j => covariance (ε₃ i) (ε₃ j) μ
    ∀ _hSigma₃ : Sigma₃.PosDef,
    let F := conditionalGranger μ ε₁ ε₃
    (Sigma₁ - Sigma₃).PosSemidef ∧ 0 ≤ F ∧
      (F = 0 ↔ ∀ i, P₁ i =ᵐ[μ] P₃ i) ∧
      ((∀ i, ∃ c : ℝ × (J₁ → ℝ), P₃ i = linearPredictor W₁ c) → F = 0) := by
  classical
  intro P₁ P₃ ε₁ ε₃ Sigma₁ Sigma₃ hSigma₃ F
  let D := fun i ω => P₃ i ω - P₁ i ω
  let C : Matrix ι ι ℝ := fun i j => covariance (D i) (D j) μ
  have hP₁ (i) : MemLp (P₁ i) 2 μ := predictor_memLp μ W₁ hW₁ (b₁ i)
  have hP₃ (i) : MemLp (P₃ i) 2 μ := predictor_memLp μ W₃ hW₃ (b₃ i)
  have hε₃ (i) : MemLp (ε₃ i) 2 μ := (hU i).sub (hP₃ i)
  have hD (i) : MemLp (D i) 2 μ := (hP₃ i).sub (hP₁ i)
  have hmeanD (i) : (∫ ω, D i ω ∂μ) = 0 := by
    have h₁ := fit_mean_zero μ U W₁ hU hW₁ b₁ hfit₁ i
    have h₃ := fit_mean_zero μ U W₃ hU hW₃ b₃ hfit₃ i
    rw [integral_sub ((hU i).integrable one_le_two) ((hP₁ i).integrable one_le_two)] at h₁
    rw [integral_sub ((hU i).integrable one_le_two) ((hP₃ i).integrable one_le_two)] at h₃
    change (∫ ω, P₃ i ω - P₁ i ω ∂μ) = 0
    rw [integral_sub ((hP₃ i).integrable one_le_two) ((hP₁ i).integrable one_le_two)]
    linarith
  have hcross (i j) : covariance (ε₃ i) (D j) μ = 0 := by
    obtain ⟨c, hc⟩ := hnest (b₁ j)
    change covariance (ε₃ i) (fun ω => P₃ j ω - P₁ j ω) μ = 0
    rw [covariance_fun_sub_right (hε₃ i) (hP₃ j) (hP₁ j)]
    have h₃ := fit_covariance_zero μ U W₃ hU hW₃ b₃ hfit₃ i (b₃ j)
    have h₁ := fit_covariance_zero μ U W₃ hU hW₃ b₃ hfit₃ i c
    rw [hc] at h₁
    exact sub_eq_zero.mpr (h₃.trans h₁.symm)
  have hgap : Sigma₁ - Sigma₃ = C := by
    have hε (i) : ε₁ i = ε₃ i + D i := by
      funext ω
      change U i ω - P₁ i ω = (U i ω - P₃ i ω) + (P₃ i ω - P₁ i ω)
      ring
    ext i j
    change covariance (ε₁ i) (ε₁ j) μ - covariance (ε₃ i) (ε₃ j) μ = covariance (D i) (D j) μ
    rw [hε i, hε j, covariance_add_left (hε₃ i) (hD i) ((hε₃ j).add (hD j)),
      covariance_add_right (hε₃ i) (hε₃ j) (hD j),
      covariance_add_right (hD i) (hε₃ j) (hD j), hcross i j,
      covariance_comm (D i) (ε₃ j), hcross j i]
    ring
  have hPSD : (Sigma₁ - Sigma₃).PosSemidef := by
    rw [hgap]
    exact posSemidef_covariance_matrix hD
  have hC0 : C = 0 ↔ ∀ i, P₁ i =ᵐ[μ] P₃ i := by
    constructor
    · intro h i
      have hv : variance (D i) μ = 0 := by
        rw [← covariance_self (hD i).aemeasurable]
        exact congrFun (congrFun h i) i
      have hd := ae_eq_integral_of_variance_eq_zero (hD i) hv
      rw [hmeanD i] at hd
      filter_upwards [hd] with ω hω
      exact (sub_eq_zero.mp hω).symm
    · intro h
      ext i j
      change covariance (D i) (D j) μ = 0
      rw [covariance_eq_sub (hD i) (hD j), hmeanD i, hmeanD j, mul_zero, sub_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [h i] with ω hω
      simp [D, hω]
  obtain ⟨hdet, hdet_eq⟩ := determinant_gap Sigma₁ Sigma₃ hSigma₃ hPSD
  have hpos : 0 < Sigma₁.det / Sigma₃.det :=
    div_pos (lt_of_lt_of_le hSigma₃.det_pos hdet) hSigma₃.det_pos
  have hzero : F = 0 ↔ Sigma₁ = Sigma₃ := by
    constructor
    · intro h
      have hr := Real.eq_one_of_pos_of_log_eq_zero hpos h
      exact hdet_eq.mp ((div_eq_one_iff_eq hSigma₃.det_pos.ne').mp hr)
    · intro h
      change Real.log (Sigma₁.det / Sigma₃.det) = 0
      rw [h, div_self hSigma₃.det_pos.ne', Real.log_one]
  have hiff : F = 0 ↔ ∀ i, P₁ i =ᵐ[μ] P₃ i := by
    rw [hzero, ← sub_eq_zero, hgap, hC0]
  refine ⟨hPSD, Real.log_nonneg ((le_div_iff₀ hSigma₃.det_pos).mpr (by simpa using hdet)),
    hiff, ?_⟩
  intro hback
  choose c hc using hback
  have hfitc : IsLeastSquaresFit μ U W₁ c := by
    intro i d
    obtain ⟨e, he⟩ := hnest d
    have h := hfit₃ i e
    rw [he] at h
    change (∫ ω, (U i ω - P₃ i ω) ^ 2 ∂μ) ≤ _ at h
    rw [hc i] at h
    exact h
  apply hiff.mpr
  intro i
  simpa only [hc i] using fit_predictions_eq μ U W₁ hU hW₁ b₁ c hfit₁ hfitc i

/-- **Conditional Granger causality of differenced series, in the time domain.**
Fit the `X` equation of the joint VARs `(Δ^k X, Δ^k Z)` and
`(Δ^k X, Δ^k Y, Δ^k Z)` by population least squares using the same `p` past lags.
The other response equations are separable and do not affect these fits. The intercepts
account for means. Assume finite coordinate sets, square integrability of the differenced
series, and positive definite full-model error covariance `Σ₃`. These are the finite-order,
finite-variance, nonsingular conditions for the source's log-determinant formula.

Both population fits exist under these moment conditions. For any choices of fitted
coefficients, `F = log (det Σ₁ / det Σ₃)` is nonnegative: nesting gives positive semidefinite
`Σ₁ - Σ₃`. It is zero exactly when adding the past of `Y` leaves the optimal prediction
of every `X` coordinate unchanged almost surely. In particular, it is zero if all
past-`Y` coefficients in the full `X` equation vanish. This is the source's entirely
`Z`-mediated case, interpreted as a sufficient linear-prediction condition. No uniqueness
of coefficients is required. For a single `X` coordinate the formula is the logarithm
of the ratio of residual variances.

The statement applies at each time, hence also to stationary `k`-th differences of
ARIMA series; the nested-projection property requires only the stated moment conditions.

Source: C. Zou, C. Ladroue, S. Guo and J. Feng, "Identifying interactions in the time and
frequency domains in local and global networks - A Granger Causality Approach",
BMC Bioinformatics 11, 337 (2010), Methods, conditional Granger causality in the time
domain, Eqs. (1)-(6), https://doi.org/10.1186/1471-2105-11-337. -/
public theorem conditional_granger_properties
    {Ω ιX ιY ιZ : Type*} [MeasurableSpace Ω]
    [Fintype ιX] [DecidableEq ιX] [Nonempty ιX] [Fintype ιY] [Fintype ιZ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℤ → ιX → Ω → ℝ) (Y : ℤ → ιY → Ω → ℝ) (Z : ℤ → ιZ → Ω → ℝ)
    (k p : ℕ) (t : ℤ)
    (hX : ∀ (s : ℤ) (i : ιX), MemLp (kthDifference k X s i) 2 μ)
    (hY : ∀ (s : ℤ) (i : ιY), MemLp (kthDifference k Y s i) 2 μ)
    (hZ : ∀ (s : ℤ) (i : ιZ), MemLp (kthDifference k Z s i) 2 μ) :
    let dX := kthDifference k X
    let dY := kthDifference k Y
    let dZ := kthDifference k Z
    let W₁ := pastRegressors (fun s => Sum.elim (dX s) (dZ s)) p t
    let W₃ := pastRegressors (fun s => Sum.elim (dX s) (Sum.elim (dY s) (dZ s))) p t
    (∃ (b₁ : ιX → ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ))
      (b₃ : ιX → ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ)),
      IsLeastSquaresFit μ (dX t) W₁ b₁ ∧ IsLeastSquaresFit μ (dX t) W₃ b₃) ∧
    ∀ (b₁ : ιX → ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ))
      (b₃ : ιX → ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ))
      (hfit₁ : IsLeastSquaresFit μ (dX t) W₁ b₁)
      (hfit₃ : IsLeastSquaresFit μ (dX t) W₃ b₃),
    let P₁ := fun i => linearPredictor W₁ (b₁ i)
    let P₃ := fun i => linearPredictor W₃ (b₃ i)
    let ε₁ := fun i ω => dX t i ω - P₁ i ω
    let ε₃ := fun i ω => dX t i ω - P₃ i ω
    let Sigma₁ : Matrix ιX ιX ℝ := fun i j => covariance (ε₁ i) (ε₁ j) μ
    let Sigma₃ : Matrix ιX ιX ℝ := fun i j => covariance (ε₃ i) (ε₃ j) μ
    ∀ (hSigma₃ : Sigma₃.PosDef),
    let F := conditionalGranger μ ε₁ ε₃
    (Sigma₁ - Sigma₃).PosSemidef ∧
    0 ≤ F ∧
    (F = 0 ↔ ∀ i : ιX, P₁ i =ᵐ[μ] P₃ i) ∧
    ((∀ (i : ιX) (l : Fin p) (j : ιY), (b₃ i).2 (l, Sum.inr (Sum.inl j)) = 0) →
      F = 0) ∧
    (∀ i : ιX, (∀ j : ιX, j = i) →
      F = Real.log (variance (ε₁ i) μ / variance (ε₃ i) μ)) := by
  intro dX dY dZ W₁ W₃
  have hW₁ : ∀ a, MemLp (W₁ a) 2 μ := by
    rintro ⟨l, i | j⟩
    · exact hX _ i
    · exact hZ _ j
  have hW₃ : ∀ a, MemLp (W₃ a) 2 μ := by
    rintro ⟨l, i | (j | z)⟩
    · exact hX _ i
    · exact hY _ j
    · exact hZ _ z
  have hnest : ∀ c : ℝ × ((Fin p × (ιX ⊕ ιZ)) → ℝ),
      ∃ d : ℝ × ((Fin p × (ιX ⊕ (ιY ⊕ ιZ))) → ℝ),
        linearPredictor W₃ d = linearPredictor W₁ c :=
    fun c => ⟨extendCoefficients p c, extend_predictor dX dY dZ p t c⟩
  constructor
  · obtain ⟨b₁, h₁⟩ := exists_fit μ (dX t) W₁ (hX t) hW₁
    obtain ⟨b₃, h₃⟩ := exists_fit μ (dX t) W₃ (hX t) hW₃
    exact ⟨b₁, b₃, h₁, h₃⟩
  · intro b₁ b₃ hfit₁ hfit₃ P₁ P₃ ε₁ ε₃ Sigma₁ Sigma₃ hSigma₃ F
    have h := nested_properties μ (dX t) W₁ W₃ (hX t) hW₁ hW₃ hnest
      b₁ b₃ hfit₁ hfit₃ hSigma₃
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · intro hYzero
      apply h.2.2.2
      intro i
      exact ⟨((b₃ i).1, fun a => Sum.elim (fun j => (b₃ i).2 (a.1, Sum.inl j))
        (fun j => (b₃ i).2 (a.1, Sum.inr (Sum.inr j))) a.2),
        restrict_predictor dX dY dZ p t (b₃ i) (hYzero i)⟩
    · intro i hi
      have : Subsingleton ιX := ⟨fun a b => (hi a).trans (hi b).symm⟩
      change Real.log (Sigma₁.det / Sigma₃.det) = _
      rw [Matrix.det_eq_elem_of_subsingleton Sigma₁ i, Matrix.det_eq_elem_of_subsingleton Sigma₃ i]
      have hε₁ : MemLp (ε₁ i) 2 μ := (hX t i).sub (predictor_memLp μ W₁ hW₁ (b₁ i))
      have hε₃ : MemLp (ε₃ i) 2 μ := (hX t i).sub (predictor_memLp μ W₃ hW₃ (b₃ i))
      change Real.log (covariance (ε₁ i) (ε₁ i) μ / covariance (ε₃ i) (ε₃ i) μ) = _
      rw [covariance_self hε₁.aemeasurable, covariance_self hε₃.aemeasurable]

end WantedExt.Biology.ConditionalGrangerWanted
