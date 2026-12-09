/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearQuadraticRegulator
public import MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# The Riccati recursion converges to the stabilizing solution

Work in progress.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

open Matrix Filter Topology

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]

/-! ### Convergent matrices, stabilizability and detectability -/

-- The square matrix `X` is convergent: every complex eigenvalue of `X` has modulus less than `1`.
def IsConvergent {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (X.map (RCLike.map ℝ ℂ))) μ → ‖μ‖ < 1

-- `(A, B)` is stabilizable: some `F` makes `A + B F` convergent.
def IsStabilizable [DecidableEq σ] (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) : Prop :=
  ∃ F : Matrix ι σ ℝ, IsConvergent (A + B * F)

-- `(C, A)` is detectable: some `L` makes `A + L C` convergent.
def IsDetectable [DecidableEq σ] {κ : Type*} [Fintype κ] (C : Matrix κ σ ℝ) (A : Matrix σ σ ℝ) :
    Prop :=
  ∃ L : Matrix σ κ ℝ, IsConvergent (A + L * C)

-- A definite seminorm on square real matrices: the sup norm of the entries.
private noncomputable def entrySeminorm (κ : Type*) [Fintype κ] : Seminorm ℝ (Matrix κ κ ℝ) :=
  (normSeminorm ℝ (κ → κ → ℝ)).comp (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

private theorem entrySeminorm_definite {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ)
    (h : entrySeminorm κ B = 0) : B = 0 := by
  simp only [entrySeminorm, Seminorm.comp_apply, coe_normSeminorm, norm_eq_zero] at h
  exact ((Matrix.ofLinearEquiv ℝ).symm.map_eq_zero_iff).1 h

open MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations in
-- The powers of a convergent matrix tend to zero.
theorem IsConvergent.tendsto_pow {κ : Type*} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ ℝ}
    (hX : IsConvergent X) : Tendsto (fun k : ℕ => X ^ k) atTop (𝓝 0) := by
  have h := exponential_stability_linear_difference_equations (𝕜 := ℝ) X (entrySeminorm κ)
    entrySeminorm_definite
  have htraj : ∀ x : κ → ℝ, Tendsto (fun k : ℕ => (X ^ k).mulVec x) atTop (𝓝 0) :=
    h.2.1.1 (h.1.1 hX)
  have key : Tendsto (fun k : ℕ => (fun i j => (X ^ k) i j : κ → κ → ℝ)) atTop
      (𝓝 (fun _ _ => (0 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have := (tendsto_pi_nhds.1 (htraj (Pi.single j 1))) i
    simpa [Matrix.mulVec_single_one] using this
  exact key

/-! ### Algebra of the Riccati update -/

omit [DecidableEq ι] in
private theorem transpose_eq_of_posSemidef' {κ : Type*} {P : Matrix κ κ ℝ}
    (hP : P.PosSemidef) : Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.isHermitian

variable {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ}
  {M M₁ M₂ : Matrix σ σ ℝ}

-- The gain solves `(R + Bᵀ M B) K = Bᵀ M A`.
theorem gain_spec (hS : IsUnit (R + Bᵀ * M * B).det) :
    (R + Bᵀ * M * B) * riccatiGain A B R M = Bᵀ * M * A :=
  Matrix.mul_nonsing_inv_cancel_left _ _ hS

-- `Bᵀ M (A - B K) = R K`.
theorem transpose_mul_mul_sub_gain (hS : IsUnit (R + Bᵀ * M * B).det) :
    Bᵀ * M * (A - B * riccatiGain A B R M) = R * riccatiGain A B R M := by
  have h := gain_spec (A := A) hS
  rw [Matrix.add_mul] at h
  rw [Matrix.mul_sub, ← h, ← Matrix.mul_assoc (Bᵀ * M) B]
  abel

-- The update in the form `Q + Aᵀ M (A - B K)`.
theorem riccatiMap_eq_add_mul_sub_gain :
    riccatiMap A B Q R M = Q + Aᵀ * M * (A - B * riccatiGain A B R M) := by
  simp only [riccatiMap, riccatiGain, Matrix.mul_sub, Matrix.mul_assoc]
  abel

-- The update in the form `Q + (A - B K)ᵀ M A`, for symmetric `M` and `R`.
theorem riccatiMap_eq_add_transpose_mul (hM : Mᵀ = M) (hR : Rᵀ = R) :
    riccatiMap A B Q R M = Q + (A - B * riccatiGain A B R M)ᵀ * M * A := by
  have hST : (R + Bᵀ * (M * B))ᵀ = R + Bᵀ * (M * B) := by
    rw [transpose_add, hR, transpose_mul, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  simp only [riccatiMap, riccatiGain, transpose_sub, transpose_mul, transpose_nonsing_inv,
    transpose_transpose, hM, Matrix.sub_mul, Matrix.mul_assoc, hST]
  abel

-- `(A - B K)ᵀ M B = Kᵀ R`, for symmetric `M` and `R`.
theorem transpose_sub_gain_mul (hM : Mᵀ = M) (hR : Rᵀ = R) (hS : IsUnit (R + Bᵀ * M * B).det) :
    (A - B * riccatiGain A B R M)ᵀ * M * B = (riccatiGain A B R M)ᵀ * R := by
  have h := congrArg Matrix.transpose (transpose_mul_mul_sub_gain (A := A) hS)
  rw [transpose_mul, transpose_mul, transpose_transpose, hM, transpose_mul, hR] at h
  rw [← h, Matrix.mul_assoc]

-- The difference of two updates: `R(M₁) - R(M₂) = (A - B K₁)ᵀ (M₁ - M₂) (A - B K₂)`.
theorem riccatiMap_sub_riccatiMap (hM₁ : M₁ᵀ = M₁) (hR : Rᵀ = R)
    (hS₁ : IsUnit (R + Bᵀ * M₁ * B).det) (hS₂ : IsUnit (R + Bᵀ * M₂ * B).det) :
    riccatiMap A B Q R M₁ - riccatiMap A B Q R M₂ =
      (A - B * riccatiGain A B R M₁)ᵀ * (M₁ - M₂) * (A - B * riccatiGain A B R M₂) := by
  have h1 : (A - B * riccatiGain A B R M₁)ᵀ * M₁ * (A - B * riccatiGain A B R M₂) =
      riccatiMap A B Q R M₁ - Q - (riccatiGain A B R M₁)ᵀ * R * riccatiGain A B R M₂ := by
    rw [riccatiMap_eq_add_transpose_mul (A := A) (B := B) (Q := Q) hM₁ hR, Matrix.mul_sub,
      ← Matrix.mul_assoc _ B, transpose_sub_gain_mul hM₁ hR hS₁]
    abel
  have h2 : (A - B * riccatiGain A B R M₁)ᵀ * M₂ * (A - B * riccatiGain A B R M₂) =
      riccatiMap A B Q R M₂ - Q - (riccatiGain A B R M₁)ᵀ * R * riccatiGain A B R M₂ := by
    rw [riccatiMap_eq_add_mul_sub_gain (A := A) (B := B) (Q := Q) (R := R) (M := M₂),
      transpose_sub, Matrix.sub_mul, Matrix.sub_mul, transpose_mul,
      Matrix.mul_assoc (riccatiGain A B R M₁)ᵀ Bᵀ M₂,
      Matrix.mul_assoc (riccatiGain A B R M₁)ᵀ (Bᵀ * M₂), transpose_mul_mul_sub_gain (A := A) hS₂,
      ← Matrix.mul_assoc]
    abel
  rw [Matrix.mul_sub (A - B * riccatiGain A B R M₁)ᵀ M₁ M₂, Matrix.sub_mul, h1, h2]
  abel

omit [DecidableEq ι] in
-- A positive semidefinite matrix is symmetric.
theorem transpose_eq_of_posSemidef {κ : Type*} {P : Matrix κ κ ℝ} (hP : P.PosSemidef) : Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.isHermitian

omit [Fintype ι] [DecidableEq ι] in
-- `R + Bᵀ M B` is positive definite for positive definite `R` and positive semidefinite `M`.
theorem posDef_add_of_posSemidef (hR : R.PosDef) (hM : M.PosSemidef) :
    (R + Bᵀ * M * B).PosDef := by
  have hBMB : (Bᵀ * M * B).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hM.conjTranspose_mul_mul_same B
  exact hR.add_posSemidef hBMB

-- `R + Bᵀ M B` is invertible for positive definite `R` and positive semidefinite `M`.
theorem isUnit_det_of_posSemidef (hR : R.PosDef) (hM : M.PosSemidef) :
    IsUnit (R + Bᵀ * M * B).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_of_posSemidef hR hM).isUnit

/-! ### Uniqueness among stabilizing solutions -/

-- Two positive semidefinite fixed points of the update with convergent closed-loop matrices are
-- equal.
theorem eq_of_isConvergent [DecidableEq σ] {P₁ P₂ : Matrix σ σ ℝ} (hR : R.PosDef)
    (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) (hfix₁ : riccatiMap A B Q R P₁ = P₁)
    (hfix₂ : riccatiMap A B Q R P₂ = P₂)
    (hc₁ : IsConvergent (A - B * riccatiGain A B R P₁))
    (hc₂ : IsConvergent (A - B * riccatiGain A B R P₂)) : P₁ = P₂ := by
  set X₁ := A - B * riccatiGain A B R P₁
  set X₂ := A - B * riccatiGain A B R P₂
  have hstep : P₁ - P₂ = X₁ᵀ * (P₁ - P₂) * X₂ := by
    conv_lhs => rw [← hfix₁, ← hfix₂]
    exact riccatiMap_sub_riccatiMap (transpose_eq_of_posSemidef hP₁)
      (transpose_eq_of_posSemidef hR.posSemidef) (isUnit_det_of_posSemidef hR hP₁)
      (isUnit_det_of_posSemidef hR hP₂)
  have hpow : ∀ j : ℕ, P₁ - P₂ = (X₁ ^ j)ᵀ * (P₁ - P₂) * X₂ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc P₁ - P₂ = (X₁ ^ j)ᵀ * (P₁ - P₂) * X₂ ^ j := ih
        _ = (X₁ ^ j)ᵀ * (X₁ᵀ * (P₁ - P₂) * X₂) * X₂ ^ j := by rw [← hstep]
        _ = (X₁ ^ (j + 1))ᵀ * (P₁ - P₂) * X₂ ^ (j + 1) := by
          rw [pow_succ' X₁, pow_succ' X₂, transpose_mul]
          simp only [Matrix.mul_assoc]
  have hlim : Tendsto (fun j : ℕ => (X₁ ^ j)ᵀ * (P₁ - P₂) * X₂ ^ j) atTop
      (𝓝 ((0 : Matrix σ σ ℝ)ᵀ * (P₁ - P₂) * 0)) :=
    (((continuous_id.matrix_transpose).tendsto 0).comp hc₁.tendsto_pow).mul tendsto_const_nhds
      |>.mul hc₂.tendsto_pow
  have hconst : Tendsto (fun _ : ℕ => P₁ - P₂) atTop (𝓝 ((0 : Matrix σ σ ℝ)ᵀ * (P₁ - P₂) * 0)) :=
    hlim.congr fun j => (hpow j).symm
  have := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [Matrix.mul_zero] at this
  exact sub_eq_zero.1 this

end CSLibExt.MachineLearning.LinearQuadraticRegulator
