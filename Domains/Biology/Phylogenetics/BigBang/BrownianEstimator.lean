/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BigBang.Basic
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Brownian information and the root estimator -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

namespace Domains.Biology.Phylogenetics.BigBang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Brownian information per unit inverse variance rate: `1ᵀ V⁻¹ 1`. The inverse is
Mathlib's totalized matrix inverse, and the statistical interpretation is for nonsingular
covariance matrices.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2 and Lemma 1](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def information (V : Matrix ι ι ℝ) : ℝ :=
  (1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ (1 : ι → ℝ))

/-- The Brownian root MLE formula `I⁻¹ (1ᵀ V⁻¹ y)`, where `I = 1ᵀ V⁻¹ 1`. The expression is
totalized outside the nonsingular covariance setting.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2, formula preceding Lemma 1](https://arxiv.org/abs/2111.07445v1). -/
noncomputable def rootEstimate (V : Matrix ι ι ℝ) (y : ι → ℝ) : ℝ :=
  (information V)⁻¹ * ((1 : ι → ℝ) ⬝ᵥ (V⁻¹ *ᵥ y))

/-- For at least one tip and positive-definite covariance, the Brownian information is positive.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1), for the information.

Positivity is derived here by evaluating the inverse quadratic form on the nonzero ones vector. -/
theorem information_pos [Nonempty ι] {V : Matrix ι ι ℝ} (hV : V.PosDef) : 0 < information V := by
  exact hV.inv.dotProduct_mulVec_pos (one_ne_zero : (1 : ι → ℝ) ≠ 0)

private theorem constDesign_gram (V : Matrix ι ι ℝ) :
    let X : Matrix ι Unit ℝ := Matrix.of fun _ _ => 1
    Xᵀ * V⁻¹ * X = Matrix.of (fun _ _ => information V : Unit → Unit → ℝ) := by
  dsimp only
  rw [Matrix.mul_assoc]
  ext i j
  simp [information, dotProduct, Matrix.mulVec, Matrix.mul_apply]

/-- The root estimator is the existing generalized least-squares estimator with an intercept
as its only design column.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2](https://arxiv.org/abs/2111.07445v1), for the root estimate.

This identification with the single-column GLS interface is derived here. -/
theorem rootEstimate_eq_glsEstimate (V : Matrix ι ι ℝ) (y : ι → ℝ) :
    rootEstimate V y =
      MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge.glsEstimator
        (fun _ _ => (1 : ℝ) : Matrix ι Unit ℝ) V y () := by
  let X : Matrix ι Unit ℝ := Matrix.of fun _ _ => 1
  let J : Matrix Unit Unit ℝ := Matrix.of fun _ _ => information V
  change rootEstimate V y = (((Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) *ᵥ y) ()
  have hX : Xᵀ * V⁻¹ * X = J := constDesign_gram V
  have hi : J⁻¹ = Matrix.diagonal (fun _ => (information V)⁻¹) := by
    rw [Matrix.inv_subsingleton]
    simp only [J, Matrix.of_apply, Ring.inverse_eq_inv]
  rw [hX, hi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [rootEstimate, X, Matrix.transpose_apply, dotProduct, Matrix.mulVec]

private theorem rootEstimate_eq_weighted {V : Matrix ι ι ℝ} (hV : V.PosDef) (y : ι → ℝ) :
    rootEstimate V y = (information V)⁻¹ * ((V⁻¹ *ᵥ (1 : ι → ℝ)) ⬝ᵥ y) := by
  have hs : (V⁻¹)ᵀ = V⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq
  unfold rootEstimate
  congr 1
  calc
    _ = (1 : ι → ℝ) ⬝ᵥ ((V⁻¹)ᵀ *ᵥ y) := by rw [hs]
    _ = y ⬝ᵥ (V⁻¹ *ᵥ (1 : ι → ℝ)) := dotProduct_transpose_mulVec _ _ _
    _ = _ := dotProduct_comm _ _

/-- For square-integrable observations with covariance `σ² V`, positive-definite `V` and
at least one leaf, the Brownian root estimate has variance `σ² / I`. Gaussianity is not
needed for this variance identity.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2 and Lemma 1](https://arxiv.org/abs/2111.07445v1), for the Gaussian case.

The covariance-only version is derived here by bilinearity and multiplication by `V V⁻¹`. -/
theorem variance_rootEstimate [Nonempty ι] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (σ : ℝ) (Y : Ω → ι → ℝ) (hY : ∀ i, MemLp (fun ω => Y ω i) 2 ν)
    (hcov : ∀ i j, cov[fun ω => Y ω i, fun ω => Y ω j; ν] = σ ^ 2 * V i j) :
    Var[fun ω => rootEstimate V (Y ω); ν] = σ ^ 2 / information V := by
  let a := V⁻¹ *ᵥ (1 : ι → ℝ)
  have hI := information_pos hV
  have hsum : a ⬝ᵥ (V *ᵥ a) = information V := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit), Matrix.one_mulVec, dotProduct_comm]
    rfl
  have hquad : ∑ i, ∑ j, a i * (a j * (σ ^ 2 * V i j)) = σ ^ 2 * information V := by
    rw [← hsum]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmem : MemLp (fun ω => a ⬝ᵥ Y ω) 2 ν := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun i _ => (hY i).const_mul _
  simp_rw [rootEstimate_eq_weighted hV]
  change Var[fun ω => (information V)⁻¹ * (a ⬝ᵥ Y ω); ν] = _
  rw [variance_const_mul, ← covariance_self hmem.aestronglyMeasurable.aemeasurable]
  simp only [dotProduct]
  rw [covariance_fun_sum_fun_sum (X := fun i ω => a i * Y ω i)
    (Y := fun j ω => a j * Y ω j) (fun i => (hY i).const_mul _) (fun j => (hY j).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  rw [hquad]
  field_simp [hI.ne']

/-- Under the Brownian leaf law with positive-definite shared-path covariance and a nonempty
leaf set, the root estimate has variance `σ² / (1ᵀ V⁻¹ 1)`.

Source: Ho and Dinh, [arXiv:2111.07445v1, §2 and Lemma 1](https://arxiv.org/abs/2111.07445v1). -/
theorem variance_brownianRootEstimate {V : Type*} [Fintype V] [DecidableEq V]
    (T : Tree V) [Nonempty T.Leaf] (hV : T.covariance.PosDef) (μ σ : ℝ) :
    Var[fun y => rootEstimate T.covariance (fun i => y i); T.brownianLaw μ σ] =
      σ ^ 2 / information T.covariance := by
  let m : EuclideanSpace ℝ T.Leaf := WithLp.toLp 2 fun _ => μ
  let C : Matrix T.Leaf T.Leaf ℝ := σ ^ 2 • T.covariance
  let ν : Measure (EuclideanSpace ℝ T.Leaf) := multivariateGaussian m C
  have hν : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have hG : IsGaussian ν := by dsimp only [ν]; infer_instance
  have hL (i : T.Leaf) : MemLp (fun y : EuclideanSpace ℝ T.Leaf => y i) 2 ν :=
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by norm_num)
  have hC : C.PosSemidef := T.covariance_posSemidef.smul (sq_nonneg σ)
  have hcv (i j : T.Leaf) : cov[fun y => y i, fun y => y j; ν] = σ ^ 2 * T.covariance i j :=
    covariance_eval_multivariateGaussian (μ := m) hC i j
  change Var[fun y => rootEstimate T.covariance (fun i => y i); ν] = _
  exact variance_rootEstimate (ν := ν) hV σ (fun y i => y i) hL hcv

end Domains.Biology.Phylogenetics.BigBang
