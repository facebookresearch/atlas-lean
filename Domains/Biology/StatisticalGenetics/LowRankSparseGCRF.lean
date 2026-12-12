/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.NuclearNormRecovery
public import MathlibExt.LinearAlgebra.Matrix.PrecisionConvexity
public import MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Genotype-conditioned Gaussian trait networks with latent variables

The genotype vector is a fixed input: it needs no probability distribution. Projecting the joint
trait/hidden Gaussian onto the observed traits corrects both its precision and its input effects.
The empirical likelihood depends only on the two corrected blocks, while the penalty distinguishes
the sparse and latent components. Sample covariances use the zero-mean second-moment convention.
-/

@[expose] public section

noncomputable section

namespace LowRankSparseGCRF

open Matrix ProbabilityTheory MeasureTheory MetaMathlibExt
open MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery

/-- At a fixed input `z`, real precision matrix `K` and input-by-response canonical block `C`,
the conditional law is the Gaussian with mean `−K⁻¹ Cᵀ z` and covariance `K⁻¹`. Both index types
are finite with decidable equality. The statistical interpretation requires `K` positive definite;
the matrix inverse and Gaussian are Mathlib's totalized operations elsewhere.

Sources: B. Frot, L. Jostins and G. McVean, *Graphical Model Selection for Gaussian Conditional
Random Fields in the Presence of Latent Variables*, JASA 114 (2019), §2.1, Eq. (2.1). -/
def conditionalLaw {x z : Type*} [Fintype x] [DecidableEq x] [Fintype z] [DecidableEq z]
    (K : Matrix x x ℝ) (C : Matrix z x ℝ) (input : EuclideanSpace ℝ z) :
    Measure (EuclideanSpace ℝ x) :=
  multivariateGaussian (-(toEuclideanLin (K⁻¹ * Cᵀ) input)) K⁻¹

variable {m p h : ℕ}

/-- With `p` observed traits, `h` hidden variables and `m` fixed inputs, suppose the joint
precision `M = [A B; Bᵀ D]` is positive definite and its input blocks are `E,F`. The pushforward
of the joint conditional Gaussian at any input by the observed-coordinate projection is the
conditional Gaussian with precision `A − B D⁻¹ Bᵀ` and input block `E − F D⁻¹ Bᵀ`.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), §2.1, Eq. (2.1),
https://doi.org/10.1080/01621459.2018.1434531. -/
theorem marginalLaw (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin h) ℝ)
    (D : Matrix (Fin h) (Fin h) ℝ) (E : Matrix (Fin m) (Fin p) ℝ)
    (F : Matrix (Fin m) (Fin h) ℝ) (hM : (fromBlocks A B Bᵀ D).PosDef)
    (z : EuclideanSpace ℝ (Fin m)) :
    (conditionalLaw (fromBlocks A B Bᵀ D) (blockRow E F) z).map
      (toEuclideanLin (blockRow (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin h) ℝ))) =
      conditionalLaw (schurComplement A B D) (E - F * D⁻¹ * Bᵀ) z := by
  let K := schurComplement A B D
  let M := fromBlocks A B Bᵀ D
  let P := blockRow (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin h) ℝ)
  have hD := interior_posDef hM
  let _ := hD.isUnit.invertible
  let _ := hM.isUnit.invertible
  let _ : Invertible (A - B * ⅟D * Bᵀ) := by
    rw [invOf_eq_nonsing_inv]; exact (schurComplement_posDef hM).isUnit.invertible
  have hi := invOf_fromBlocks₂₂_eq A B Bᵀ D
  simp only [invOf_eq_nonsing_inv] at hi
  have h11 : (M⁻¹).toBlocks₁₁ = K⁻¹ := congrArg Matrix.toBlocks₁₁ hi
  have h12 : (M⁻¹).toBlocks₁₂ = -(K⁻¹ * B * D⁻¹) := congrArg Matrix.toBlocks₁₂ hi
  have hd : (D⁻¹)ᵀ = D⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.inv.isHermitian.eq
  have hc : P * M⁻¹ * Pᵀ = K⁻¹ := by
    simp [P, blockRow_mul_mul_transpose, h11]
  have hm : P * M⁻¹ * (blockRow E F)ᵀ = K⁻¹ * (E - F * D⁻¹ * Bᵀ)ᵀ := by
    rw [show P = blockRow 1 0 from rfl, blockRow_mul_mul_transpose, h11, h12,
      transpose_sub, Matrix.mul_sub]
    simp [transpose_mul, hd, Matrix.mul_assoc, sub_eq_add_neg]
  change (multivariateGaussian _ M⁻¹).map (toEuclideanLin P) = multivariateGaussian _ K⁻¹
  rw [map_toEuclideanLin_multivariateGaussian _ _ hM.inv.posSemidef, hc, map_neg]
  congr 2
  apply WithLp.ofLp_injective
  change P *ᵥ ((M⁻¹ * (blockRow E F)ᵀ) *ᵥ _) = (K⁻¹ * (E - F * D⁻¹ * Bᵀ)ᵀ) *ᵥ _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hm]

/-- For `m` input and `p` trait coordinates, an effect is a pair consisting of a `p × p` trait
block and an `m × p` input block. This ambient space does not itself impose sparsity or rank.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.4). -/
abbrev Effects (m p : ℕ) := Matrix (Fin p) (Fin p) ℝ × Matrix (Fin m) (Fin p) ℝ

/-- The `(p+m) × p` matrix with an effect's trait block on top and its input block below.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.4). -/
def stack (X : Effects m p) : Matrix (Fin (p + m)) (Fin p) ℝ :=
  of fun i j => Fin.append (fun r => X.1 r j) (fun r => X.2 r j) i

/-- The latent effect has blocks `B D⁻¹ Bᵀ` and `F D⁻¹ Bᵀ`, for trait and input loadings `B,F`
on `h` hidden coordinates and hidden precision `D`. The formulas use the totalized inverse and
represent marginalization when the joint precision is positive definite.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.1). -/
def latentEffect (B : Matrix (Fin p) (Fin h) ℝ) (F : Matrix (Fin m) (Fin h) ℝ)
    (D : Matrix (Fin h) (Fin h) ℝ) : Effects m p :=
  (B * D⁻¹ * Bᵀ, F * D⁻¹ * Bᵀ)

/-- For any real loadings `B,F` and positive definite hidden precision `D`, the trait block of
the latent correction is positive semidefinite and the rank of the entire stack is at most the
number `h` of hidden coordinates (including `h = 0`).

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), §§2.1, 2.4; derived from Eq. (2.1). -/
theorem latentEffect_psd_rank (B : Matrix (Fin p) (Fin h) ℝ) (F : Matrix (Fin m) (Fin h) ℝ)
    {D : Matrix (Fin h) (Fin h) ℝ} (hD : D.PosDef) :
    (latentEffect B F D).1.PosSemidef ∧ (stack (latentEffect B F D)).rank ≤ h := by
  refine ⟨?_, ?_⟩
  · simpa only [latentEffect, conjTranspose_eq_transpose_of_trivial] using
      hD.inv.posSemidef.mul_mul_conjTranspose_same B
  · let U : Matrix (Fin (p + m)) (Fin h) ℝ :=
      of fun i j => Fin.append (fun r => B r j) (fun r => F r j) i
    have hf : stack (latentEffect B F D) = U * (D⁻¹ * Bᵀ) := by
      ext i j
      induction i using Fin.addCases <;>
        simp [stack, latentEffect, U, Matrix.mul_assoc, Matrix.mul_apply]
    rw [hf]
    exact (rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

/-- With zero hidden coordinates the latent correction vanishes in *both* blocks for arbitrary
loadings and hidden precision of the indicated empty shapes.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), §2.3, case of empty `H`. -/
@[simp] theorem latentEffect_empty (B : Matrix (Fin p) (Fin 0) ℝ) (F : Matrix (Fin m) (Fin 0) ℝ)
    (D : Matrix (Fin 0) (Fin 0) ℝ) : latentEffect B F D = 0 := by
  have hb : B = 0 := Subsingleton.elim _ _
  simp [latentEffect, hb]

/-- With no hidden coordinates and a positive definite joint precision, projection recovers
exactly the uncorrected conditional Gaussian at every fixed input: mean `−A⁻¹ Eᵀ z`, covariance
`A⁻¹`.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), §2.3, case of empty `H`. -/
theorem marginalLaw_empty (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin 0) ℝ)
    (D : Matrix (Fin 0) (Fin 0) ℝ) (E : Matrix (Fin m) (Fin p) ℝ)
    (F : Matrix (Fin m) (Fin 0) ℝ) (hM : (fromBlocks A B Bᵀ D).PosDef)
    (z : EuclideanSpace ℝ (Fin m)) :
    (conditionalLaw (fromBlocks A B Bᵀ D) (blockRow E F) z).map
      (toEuclideanLin (blockRow (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin 0) ℝ))) =
      conditionalLaw A E z := by
  have hf : F = 0 := Subsingleton.elim _ _
  simpa [schurComplement_eq_of_isEmpty, hf] using marginalLaw A B D E F hM z

/-- For real empirical second moments `Z,X,ZX` of inputs, traits and their cross-products, and
corrected blocks `(K,C)`, the negative conditional log-likelihood in the paper's scale is
`−log det K + tr(X K) + 2 tr(ZX Cᵀ) + tr(K⁻¹ Cᵀ Z C)`. This is twice the mean negative
log-likelihood up to an additive constant on `K ≻ 0`; the formula is total elsewhere.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.2). -/
def negLogLik (Z : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin p) (Fin p) ℝ)
    (ZX : Matrix (Fin m) (Fin p) ℝ) (T : Effects m p) : ℝ :=
  -Real.log T.1.det + (X * T.1).trace + 2 * (ZX * T.2ᵀ).trace +
    (T.1⁻¹ * T.2ᵀ * Z * T.2).trace

/-- For real sample matrices `Y,G` (observations in rows) and positive definite precision `K`,
the trace likelihood formed from the Gram matrices `GᵀG,YᵀY,GᵀY` is the negative log determinant
plus the residual quadratic trace with residual `R = Y + G C K⁻¹`. Scaling the rows by the
inverse square root of the sample size gives the zero-mean empirical second moments.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.2); residual identity
derived here. -/
theorem negLogLik_gram {n : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin p) ℝ)
    {K : Matrix (Fin p) (Fin p) ℝ} (hK : K.PosDef) (C : Matrix (Fin m) (Fin p) ℝ) :
    negLogLik (Gᵀ * G) (Yᵀ * Y) (Gᵀ * Y) (K,C) =
      -Real.log K.det + ((Y + G * C * K⁻¹) * K * (Y + G * C * K⁻¹)ᵀ).trace := by
  have hu := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have hi : (K⁻¹)ᵀ = K⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hK.inv.isHermitian.eq
  have hc : (G * C * Yᵀ).trace = (Gᵀ * Y * Cᵀ).trace := by
    rw [← trace_transpose (G * C * Yᵀ), transpose_mul, transpose_transpose, transpose_mul,
      trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  have hr : (Y + G * C * K⁻¹) * K = Y * K + G * C := by
    rw [Matrix.add_mul, Matrix.mul_assoc (G * C), nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [hr, transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add,
    trace_add]
  simp only [transpose_mul, hi, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
  have h₁ : (Y * (K * Yᵀ)).trace = (Yᵀ * Y * K).trace := by
    rw [trace_mul_cycle']; simp only [Matrix.mul_assoc]
  have h₂ : (Y * (Cᵀ * Gᵀ)).trace = (Gᵀ * Y * Cᵀ).trace := by
    rw [trace_mul_cycle']; simp only [Matrix.mul_assoc]
  have h₃ : (G * (C * (K⁻¹ * (Cᵀ * Gᵀ)))).trace = (K⁻¹ * Cᵀ * (Gᵀ * G) * C).trace := by
    rw [← Matrix.mul_assoc G, trace_mul_comm (G * C)]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at hc h₁ h₂ h₃
  unfold negLogLik
  simp only [Matrix.mul_assoc] at *
  linarith

/-- The feasible pairs `(S,L)` are exactly those with positive definite `S_X − L_X` and
positive semidefinite `L_X`. Neither rectangular input block is constrained separately.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.4). -/
def feasible (m p : ℕ) : Set (Effects m p × Effects m p) :=
  {θ | (θ.1.1 - θ.2.1).PosDef ∧ θ.2.1.PosSemidef}

/-- For any real sample second moments `Z,X,ZX` and weights `λ,γ`, the regularized objective at
`(S,L)` is the negative conditional log-likelihood at `S−L` plus `λ(γ ∑ᵢⱼ |Sᵢⱼ| + ‖L‖_*)`,
where both penalties use the full stacked matrices and `‖L‖_*` sums their singular values.
The estimator minimizes this function on `feasible m p` with positive weights.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.4). -/
def objective (Z : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin p) (Fin p) ℝ)
    (ZX : Matrix (Fin m) (Fin p) ℝ) (lam gamma : ℝ) (θ : Effects m p × Effects m p) : ℝ :=
  negLogLik Z X ZX (θ.1 - θ.2) + lam *
    (gamma * (∑ i, ∑ j, |stack θ.1 i j|) + nuclearNorm (stack θ.2))

/-- The estimator is the set of feasible pairs minimizing the objective among **all** feasible
pairs, for given sample second moments and weights. The definition does not assert uniqueness or
existence; the paper takes both regularization weights positive.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), Eq. (2.4). -/
def estimates (Z : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin p) (Fin p) ℝ)
    (ZX : Matrix (Fin m) (Fin p) ℝ) (lam gamma : ℝ) : Set (Effects m p × Effects m p) :=
  {θ | θ ∈ feasible m p ∧ IsMinOn (objective Z X ZX lam gamma) (feasible m p) θ}

private theorem stack_mix (U V : Effects m p) (a b : ℝ) :
    stack (a • U + b • V) = a • stack U + b • stack V := by
  ext i j
  induction i using Fin.addCases <;> simp [stack]

private theorem l1_mix (U V : Effects m p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ i, ∑ j, |stack (a • U + b • V) i j|) ≤
      a * (∑ i, ∑ j, |stack U i j|) + b * (∑ i, ∑ j, |stack V i j|) := by
  simp only [stack_mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * stack U i j) (b * stack V i j)

/-- For any positive semidefinite input second-moment matrix `Z`, arbitrary trait and cross
second-moment matrices `X,ZX`, and nonnegative real penalty weights `λ,γ`, the regularized
negative conditional log-likelihood is jointly convex in both stacked effects on its convex
feasible set. Zero weights are included as well as the paper's strictly positive ones.

Sources: B. Frot, L. Jostins and G. McVean, JASA 114 (2019), §2.4, Eq. (2.4). -/
theorem convexOn_objective {Z : Matrix (Fin m) (Fin m) ℝ} (hZ : Z.PosSemidef)
    (X : Matrix (Fin p) (Fin p) ℝ) (ZX : Matrix (Fin m) (Fin p) ℝ) {lam gamma : ℝ}
    (hlam : 0 ≤ lam) (hgamma : 0 ≤ gamma) :
    ConvexOn ℝ (feasible m p) (objective Z X ZX lam gamma) := by
  have mix {q r : ℕ} (s l t k : Matrix (Fin q) (Fin r) ℝ) (a b : ℝ) :
      (a • s + b • t) - (a • l + b • k) = a • (s - l) + b • (t - k) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨⟨A,U⟩,⟨L,W⟩⟩ h ⟨⟨B,V⟩,⟨J,Y⟩⟩ k a b ha hb hab
    change ((a • A + b • B) - (a • L + b • J)).PosDef ∧ (a • L + b • J).PosSemidef
    rw [mix]
    exact ⟨concaveOn_log_det_posDef.1 h.1 k.1 ha hb hab, (h.2.smul ha).add (k.2.smul hb)⟩
  · rintro ⟨S,L⟩ h ⟨T,J⟩ k a b ha hb hab
    let A := S.1 - L.1
    let B := T.1 - J.1
    let U := S.2 - L.2
    let V := T.2 - J.2
    have hd : a * Real.log A.det + b * Real.log B.det ≤ Real.log (a • A + b • B).det :=
      concaveOn_log_det_posDef.2 h.1 k.1 ha hb hab
    have hq := trace_inv_quadratic_convex h.1 k.1 hZ U V ha hb hab
    have hl := mul_le_mul_of_nonneg_left (l1_mix S T ha hb) hgamma
    have hn := nuclearNorm_smul_add_le (stack L) (stack J) ha hb
    rw [← stack_mix] at hn
    have hp := mul_le_mul_of_nonneg_left (add_le_add hl hn) hlam
    change objective Z X ZX lam gamma (a • S + b • T, a • L + b • J) ≤
      a * objective Z X ZX lam gamma (S,L) + b * objective Z X ZX lam gamma (T,J)
    unfold objective negLogLik
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      mix, transpose_add, transpose_smul, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
      smul_eq_mul] at *
    dsimp only [A,B,U,V] at *
    linarith only [hd, hq, hp]

end LowRankSparseGCRF
