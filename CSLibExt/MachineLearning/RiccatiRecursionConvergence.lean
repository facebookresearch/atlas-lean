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
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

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

/-! ### The iterates from zero -/

omit [Fintype ι] [DecidableEq ι] in
-- A positive semidefinite real matrix has a nonnegative quadratic form.
theorem quad_nonneg {κ : Type*} [Fintype κ] {P : Matrix κ κ ℝ} (hP : P.PosSemidef) (x : κ → ℝ) :
    0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa using hP.dotProduct_mulVec_nonneg x

-- The iterates from a positive semidefinite terminal matrix are positive semidefinite.
theorem riccatiCostToGo_posSemidef (hQ : Q.PosSemidef) (hR : R.PosDef) {Qf : Matrix σ σ ℝ}
    (hQf : Qf.PosSemidef) (j : ℕ) : (riccatiCostToGo A B Q R Qf j).PosSemidef := by
  induction j with
  | zero => exact hQf
  | succ j ih => exact riccatiMap_posSemidef hQ hR ih

omit [DecidableEq ι] in
-- With no terminal cost, the cost of a control sequence is nondecreasing in the horizon.
theorem lqrCost_zero_le_succ (hQ : Q.PosSemidef) (hR : R.PosDef) (x₀ : σ → ℝ)
    (u : ℕ → ι → ℝ) (T : ℕ) : lqrCost A B Q R 0 x₀ u T ≤ lqrCost A B Q R 0 x₀ u (T + 1) := by
  simp only [lqrCost, Matrix.zero_mulVec, dotProduct_zero, add_zero, Finset.sum_range_succ]
  have h1 := quad_nonneg hQ (lqrState A B x₀ u T)
  have h2 := quad_nonneg hR.posSemidef (u T)
  linarith

-- The iterates from zero are nondecreasing.
theorem riccatiCostToGo_zero_le_succ (hQ : Q.PosSemidef) (hR : R.PosDef) (x : σ → ℝ) (T : ℕ) :
    x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x) ≤
      x ⬝ᵥ (riccatiCostToGo A B Q R 0 (T + 1) *ᵥ x) := by
  obtain ⟨u, hu, -⟩ := lqrCost_feedback (A := A) (B := B) hQ hR Matrix.PosSemidef.zero (T + 1) x
  calc x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x) ≤ lqrCost A B Q R 0 x u T :=
        lqrCost_ge hQ hR Matrix.PosSemidef.zero T x u
    _ ≤ lqrCost A B Q R 0 x u (T + 1) := lqrCost_zero_le_succ hQ hR x u T
    _ = _ := hu

omit [DecidableEq ι] in
-- Under the feedback `u_t = F x_t`, the states are `(A + B F)^t x₀`.
theorem lqrState_feedback [DecidableEq σ] (F : Matrix ι σ ℝ) (x₀ : σ → ℝ) (t : ℕ) :
    lqrState A B x₀ (fun s => F *ᵥ ((A + B * F) ^ s *ᵥ x₀)) t = (A + B * F) ^ t *ᵥ x₀ := by
  induction t with
  | zero => simp [lqrState]
  | succ t ih =>
    rw [lqrState, ih, pow_succ']
    simp only [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, Matrix.add_mul, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
private theorem dotProduct_transpose_mulVec' {κ τ : Type*} [Fintype κ] [Fintype τ]
    (C : Matrix κ τ ℝ) (v : τ → ℝ) (w : κ → ℝ) : v ⬝ᵥ (Cᵀ *ᵥ w) = (C *ᵥ v) ⬝ᵥ w := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

omit [DecidableEq ι] in
-- The cost of the feedback `u_t = F x_t` with no terminal cost.
theorem lqrCost_feedback_eq [DecidableEq σ] (F : Matrix ι σ ℝ) (x₀ : σ → ℝ) (T : ℕ) :
    lqrCost A B Q R 0 x₀ (fun s => F *ᵥ ((A + B * F) ^ s *ᵥ x₀)) T =
      ∑ t ∈ Finset.range T,
        ((A + B * F) ^ t *ᵥ x₀) ⬝ᵥ ((Q + Fᵀ * R * F) *ᵥ ((A + B * F) ^ t *ᵥ x₀)) := by
  simp only [lqrCost, lqrState_feedback, Matrix.zero_mulVec, dotProduct_zero, add_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec']

open MathlibExt.Analysis.ExponentialStabilityLinearDifferenceEquations in
-- The entries of the powers of a convergent matrix decay geometrically.
theorem IsConvergent.exists_abs_pow_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ ℝ} (hX : IsConvergent X) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ (k : ℕ) (i j : κ), |(X ^ k) i j| ≤ C * r ^ k := by
  have h := exponential_stability_linear_difference_equations (𝕜 := ℝ) X (entrySeminorm κ)
    entrySeminorm_definite
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ := h.1.1 hX
  refine ⟨C, r, hC.le, hr0, hr1, fun k i j => le_trans ?_ (hb k)⟩
  simp only [entrySeminorm, Seminorm.comp_apply, coe_normSeminorm]
  calc |(X ^ k) i j| = ‖(Matrix.ofLinearEquiv ℝ).symm (X ^ k) i j‖ := by
        rw [Real.norm_eq_abs]; rfl
    _ ≤ ‖(Matrix.ofLinearEquiv ℝ).symm (X ^ k) i‖ := norm_le_pi_norm _ j
    _ ≤ ‖(Matrix.ofLinearEquiv ℝ).symm (X ^ k)‖ := norm_le_pi_norm _ i

omit [Fintype ι] [DecidableEq ι] in
-- Along the powers of a convergent matrix, a positive semidefinite quadratic cost is summable.
theorem summable_quad_pow [DecidableEq σ] {X : Matrix σ σ ℝ} (hX : IsConvergent X)
    {W : Matrix σ σ ℝ} (hW : W.PosSemidef) (x : σ → ℝ) :
    Summable fun t : ℕ => (X ^ t *ᵥ x) ⬝ᵥ (W *ᵥ (X ^ t *ᵥ x)) := by
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ := hX.exists_abs_pow_le
  have hS : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hy : ∀ (t : ℕ) (i : σ), |(X ^ t *ᵥ x) i| ≤ C * r ^ t * ∑ j, |x j| := by
    intro t i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb t i j) (abs_nonneg _)
  have hr2 : r ^ 2 < 1 := by nlinarith
  refine Summable.of_nonneg_of_le (fun t => quad_nonneg hW _) (fun t => ?_)
    ((summable_geometric_of_lt_one (pow_nonneg hr0 2) hr2).mul_left
      ((∑ i, ∑ j, |W i j|) * (C * ∑ j, |x j|) ^ 2))
  set y := X ^ t *ᵥ x
  set a := C * r ^ t * ∑ j, |x j|
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hC (pow_nonneg hr0 t)) hS
  calc y ⬝ᵥ (W *ᵥ y) ≤ |y ⬝ᵥ (W *ᵥ y)| := le_abs_self _
    _ = |∑ i, ∑ j, y i * (W i j * y j)| := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |y i * (W i j * y j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, a * (|W i j| * a) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hy t i) (mul_le_mul_of_nonneg_left (hy t j) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha
    _ = a ^ 2 * ∑ i, ∑ j, |W i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (∑ i, ∑ j, |W i j|) * (C * ∑ j, |x j|) ^ 2 * (r ^ 2) ^ t := by
        rw [← pow_mul, mul_comm 2 t, pow_mul]
        ring

-- Under a stabilizing feedback `F`, the iterates from zero are bounded.
theorem riccatiCostToGo_zero_le_tsum [DecidableEq σ] (hQ : Q.PosSemidef) (hR : R.PosDef)
    {F : Matrix ι σ ℝ} (hF : IsConvergent (A + B * F)) (x : σ → ℝ) (T : ℕ) :
    x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x) ≤
      ∑' t, ((A + B * F) ^ t *ᵥ x) ⬝ᵥ ((Q + Fᵀ * R * F) *ᵥ ((A + B * F) ^ t *ᵥ x)) := by
  have hFRF : (Fᵀ * R * F).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hR.posSemidef.conjTranspose_mul_mul_same F
  have hW : (Q + Fᵀ * R * F).PosSemidef := hQ.add hFRF
  calc x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x) ≤
        lqrCost A B Q R 0 x (fun s => F *ᵥ ((A + B * F) ^ s *ᵥ x)) T :=
        lqrCost_ge hQ hR Matrix.PosSemidef.zero T x _
    _ = _ := lqrCost_feedback_eq F x T
    _ ≤ _ := (summable_quad_pow hF hW x).sum_le_tsum _ fun t _ => quad_nonneg hW _

-- For stabilizable `(A, B)`, the quadratic forms of the iterates from zero converge.
theorem tendsto_quad_riccatiCostToGo_zero [DecidableEq σ] (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (x : σ → ℝ) :
    Tendsto (fun T => x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x)) atTop
      (𝓝 (⨆ T, x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x))) := by
  obtain ⟨F, hF⟩ := hstab
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ (riccatiCostToGo_zero_le_succ hQ hR x))
    ⟨∑' t, ((A + B * F) ^ t *ᵥ x) ⬝ᵥ ((Q + Fᵀ * R * F) *ᵥ ((A + B * F) ^ t *ᵥ x)), ?_⟩
  rintro _ ⟨T, rfl⟩
  exact riccatiCostToGo_zero_le_tsum hQ hR hF x T

omit [Fintype ι] [DecidableEq ι] in
-- Products of matrix-valued functions continuous at a point are continuous there.
theorem ContinuousAt.matrix_mul' {α κ τ ρ : Type*} [TopologicalSpace α] [Fintype τ]
    {f : α → Matrix κ τ ℝ} {g : α → Matrix τ ρ ℝ} {a : α} (hf : ContinuousAt f a)
    (hg : ContinuousAt g a) : ContinuousAt (fun x => f x * g x) a := by
  have h : ContinuousAt (fun p : Matrix κ τ ℝ × Matrix τ ρ ℝ => p.1 * p.2) (f a, g a) :=
    (continuous_fst.matrix_mul continuous_snd).continuousAt
  exact h.comp (f := fun x => (f x, g x)) (hf.prodMk hg)

-- The Riccati update is continuous at every positive semidefinite matrix.
theorem continuousAt_riccatiMap (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef) :
    ContinuousAt (riccatiMap A B Q R) P := by
  have hdet : IsUnit (R + Bᵀ * P * B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_add_of_posSemidef hR hP).isUnit
  have hc : Continuous fun M : Matrix σ σ ℝ => R + Bᵀ * M * B :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hinv : ContinuousAt (fun M : Matrix σ σ ℝ => (R + Bᵀ * M * B)⁻¹) P := by
    have h0 : ContinuousAt Ring.inverse (R + Bᵀ * P * B).det := by
      have := NormedRing.inverse_continuousAt hdet.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h0).comp (f := fun M : Matrix σ σ ℝ => R + Bᵀ * M * B)
      hc.continuousAt
  have c1 : Continuous fun M : Matrix σ σ ℝ => Aᵀ * M * A :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have c2 : Continuous fun M : Matrix σ σ ℝ => Aᵀ * M * B :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have c3 : Continuous fun M : Matrix σ σ ℝ => Bᵀ * M * A :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  unfold riccatiMap
  exact (continuous_const.add c1).continuousAt.sub
    (ContinuousAt.matrix_mul' (ContinuousAt.matrix_mul' (c2.continuousAt (x := P)) hinv)
      (c3.continuousAt (x := P)))

-- Stabilizability: the iterates from zero converge to a positive semidefinite fixed point.
theorem exists_tendsto_riccatiCostToGo_zero [DecidableEq σ] (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hstab : IsStabilizable A B) :
    ∃ P, P.PosSemidef ∧ riccatiMap A B Q R P = P ∧
      Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P) := by
  have hpsd : ∀ T, (riccatiCostToGo A B Q R 0 T).PosSemidef :=
    riccatiCostToGo_posSemidef hQ hR Matrix.PosSemidef.zero
  have hsymm : ∀ T i j, riccatiCostToGo A B Q R 0 T j i = riccatiCostToGo A B Q R 0 T i j :=
    fun T i j => congrFun (congrFun (transpose_eq_of_posSemidef (hpsd T)) i) j
  have hL := tendsto_quad_riccatiCostToGo_zero (A := A) (B := B) hQ hR hstab
  set L : (σ → ℝ) → ℝ := fun x => ⨆ T, x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x) with hLdef
  let e : σ → σ → ℝ := fun i => Pi.single i 1
  have hpol : ∀ T i j, riccatiCostToGo A B Q R 0 T i j =
      ((e i + e j) ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ (e i + e j)) -
        e i ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ e i) -
        e j ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ e j)) / 2 := by
    intro T i j
    simp only [e, Matrix.mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
      single_one_dotProduct, col_apply]
    rw [hsymm T i j]
    ring
  let P : Matrix σ σ ℝ := Matrix.of fun i j => (L (e i + e j) - L (e i) - L (e j)) / 2
  have hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P) := by
    have key : Tendsto (fun T => (fun i j => riccatiCostToGo A B Q R 0 T i j : σ → σ → ℝ))
        atTop (𝓝 (fun i j => P i j)) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      simp only [hpol]
      exact (((hL _).sub (hL _)).sub (hL _)).div_const 2
    exact key
  have hq : ∀ x : σ → ℝ, Tendsto (fun T => x ⬝ᵥ (riccatiCostToGo A B Q R 0 T *ᵥ x)) atTop
      (𝓝 (x ⬝ᵥ (P *ᵥ x))) := fun x =>
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hlim
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      rw [conjTranspose_apply, star_trivial]
      change (L (e j + e i) - L (e j) - L (e i)) / 2 = (L (e i + e j) - L (e i) - L (e j)) / 2
      rw [add_comm (e j)]
      ring
    · simpa using ge_of_tendsto' (hq x) fun T => quad_nonneg (hpsd T) x
  have h1 : Tendsto (fun T => riccatiMap A B Q R (riccatiCostToGo A B Q R 0 T)) atTop
      (𝓝 (riccatiMap A B Q R P)) := (continuousAt_riccatiMap hR hP).tendsto.comp hlim
  have h2 : Tendsto (fun T => riccatiMap A B Q R (riccatiCostToGo A B Q R 0 T)) atTop (𝓝 P) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  exact ⟨P, hP, tendsto_nhds_unique h1 h2, hlim⟩

/-! ### Stability of the closed loop -/

-- At a positive semidefinite fixed point, `P = (A - B K)ᵀ P (A - B K) + Q + Kᵀ R K`.
theorem eq_lyapunov_of_fixed (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B Q R P = P) :
    P = (A - B * riccatiGain A B R P)ᵀ * P * (A - B * riccatiGain A B R P) + Q +
      (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P := by
  have hS := isUnit_det_of_posSemidef (B := B) hR hP
  have h := transpose_mul_mul_sub_gain (A := A) (B := B) (R := R) (M := P) hS
  have e1 : (A - B * riccatiGain A B R P)ᵀ * P * (A - B * riccatiGain A B R P) =
      Aᵀ * P * (A - B * riccatiGain A B R P) -
        (riccatiGain A B R P)ᵀ * (Bᵀ * P * (A - B * riccatiGain A B R P)) := by
    simp only [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h] at e1
  conv_lhs => rw [← hfix, riccatiMap_eq_add_mul_sub_gain]
  rw [e1, Matrix.mul_assoc (riccatiGain A B R P)ᵀ R]
  abel

omit [Fintype ι] [DecidableEq ι] in
-- Real and imaginary parts of a real matrix applied to a complex vector.
theorem re_map_mulVec (X : Matrix σ σ ℝ) (v : σ → ℂ) (i : σ) :
    ((X.map (RCLike.map ℝ ℂ) *ᵥ v) i).re = (X *ᵥ fun j => (v j).re) i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem im_map_mulVec (X : Matrix σ σ ℝ) (v : σ → ℂ) (i : σ) :
    ((X.map (RCLike.map ℝ ℂ) *ᵥ v) i).im = (X *ᵥ fun j => (v j).im) i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

omit [Fintype ι] [DecidableEq ι] in
private theorem quad_transpose_mul {κ τ : Type*} [Fintype κ] [Fintype τ] (X : Matrix τ κ ℝ)
    (Y : Matrix τ τ ℝ) (y : κ → ℝ) : y ⬝ᵥ ((Xᵀ * Y * X) *ᵥ y) = (X *ᵥ y) ⬝ᵥ (Y *ᵥ (X *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec']

-- Under detectability of `(C, A)` with `Q = Cᵀ C`, the closed loop at a positive semidefinite
-- fixed point is convergent.
theorem isConvergent_sub_gain [DecidableEq σ] {κ : Type*} [Fintype κ] {C : Matrix κ σ ℝ}
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B Q R P = P) (hdet : IsDetectable C A) :
    IsConvergent (A - B * riccatiGain A B R P) := by
  obtain ⟨L, hL⟩ := hdet
  have hly := eq_lyapunov_of_fixed hR hP hfix
  set K := riccatiGain A B R P with hK
  set Φ := A - B * K with hΦ
  intro μ hμ
  by_contra hge'
  have hge : 1 ≤ ‖μ‖ := not_lt.1 hge'
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hvΦ : Φ.map (RCLike.map ℝ ℂ) *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
  set a : σ → ℝ := fun j => (v j).re with ha
  set b : σ → ℝ := fun j => (v j).im with hb
  have h1 : Φ *ᵥ a = μ.re • a - μ.im • b := by
    ext i
    have := congrArg Complex.re (congrFun hvΦ i)
    rw [re_map_mulVec] at this
    simpa [Complex.mul_re, a, b] using this
  have h2 : Φ *ᵥ b = μ.im • a + μ.re • b := by
    ext i
    have := congrArg Complex.im (congrFun hvΦ i)
    rw [im_map_mulVec] at this
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    linarith
  have hsplit : ∀ y : σ → ℝ, y ⬝ᵥ (P *ᵥ y) =
      (Φ *ᵥ y) ⬝ᵥ (P *ᵥ (Φ *ᵥ y)) + (C *ᵥ y) ⬝ᵥ (C *ᵥ y) + (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y)) := by
    intro y
    conv_lhs => rw [hly]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, quad_transpose_mul,
      quad_transpose_mul, hQ, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec']
  have hrot : (Φ *ᵥ a) ⬝ᵥ (P *ᵥ (Φ *ᵥ a)) + (Φ *ᵥ b) ⬝ᵥ (P *ᵥ (Φ *ᵥ b)) =
      (μ.re * μ.re + μ.im * μ.im) * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) := by
    rw [h1, h2]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_add, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring
  have hμ1 : 1 ≤ μ.re * μ.re + μ.im * μ.im := by
    have := Complex.sq_norm μ
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg μ]
  have hPa := quad_nonneg hP a
  have hPb := quad_nonneg hP b
  have hCa : 0 ≤ (C *ᵥ a) ⬝ᵥ (C *ᵥ a) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hCb : 0 ≤ (C *ᵥ b) ⬝ᵥ (C *ᵥ b) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hRa := quad_nonneg hR.posSemidef (K *ᵥ a)
  have hRb := quad_nonneg hR.posSemidef (K *ᵥ b)
  have hsa := hsplit a
  have hsb := hsplit b
  have hzero : (C *ᵥ a) ⬝ᵥ (C *ᵥ a) + (C *ᵥ b) ⬝ᵥ (C *ᵥ b) + (K *ᵥ a) ⬝ᵥ (R *ᵥ (K *ᵥ a)) +
      (K *ᵥ b) ⬝ᵥ (R *ᵥ (K *ᵥ b)) = 0 := by nlinarith
  have hCa0 : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hCb0 : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hKa0 : K *ᵥ a = 0 := by
    by_contra hne
    have := hR.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  have hKb0 : K *ᵥ b = 0 := by
    by_contra hne
    have := hR.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  have hXa : (A + L * C) *ᵥ a = μ.re • a - μ.im • b := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hCa0, Matrix.mulVec_zero, add_zero, ← h1, hΦ,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hKa0, Matrix.mulVec_zero, sub_zero]
  have hXb : (A + L * C) *ᵥ b = μ.im • a + μ.re • b := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hCb0, Matrix.mulVec_zero, add_zero, ← h2, hΦ,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hKb0, Matrix.mulVec_zero, sub_zero]
  have heq : (A + L * C).map (RCLike.map ℝ ℂ) *ᵥ v = μ • v := by
    ext i
    apply Complex.ext
    · rw [re_map_mulVec, hXa]
      simp [Complex.mul_re, a, b]
    · rw [im_map_mulVec, hXb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_im, a, b]
      ring
  have hev : Module.End.HasEigenvalue (Matrix.toLin' ((A + L * C).map (RCLike.map ℝ ℂ))) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply] using heq), hv.2⟩)
  exact absurd (hL μ hev) (not_lt.2 hge)

-- `Cᵀ C` is positive semidefinite.
theorem posSemidef_transpose_mul_self' {κ τ : Type*} [Fintype κ] [Finite τ] (C : Matrix κ τ ℝ) :
    (Cᵀ * C).PosSemidef := by
  have := Fintype.ofFinite τ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec']
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-! ### Uniqueness among positive semidefinite solutions -/

-- Under detectability of `(C, A)` with `Q = Cᵀ C`, two positive semidefinite solutions of the
-- algebraic Riccati equation are equal.
theorem eq_of_fixed [DecidableEq σ] {κ : Type*} [Fintype κ] {C : Matrix κ σ ℝ} (hQ : Q = Cᵀ * C)
    (hR : R.PosDef) (hdet : IsDetectable C A) {P₁ P₂ : Matrix σ σ ℝ} (hP₁ : P₁.PosSemidef)
    (hP₂ : P₂.PosSemidef) (hfix₁ : riccatiMap A B Q R P₁ = P₁)
    (hfix₂ : riccatiMap A B Q R P₂ = P₂) : P₁ = P₂ :=
  eq_of_isConvergent hR hP₁ hP₂ hfix₁ hfix₂ (isConvergent_sub_gain hQ hR hP₁ hfix₁ hdet)
    (isConvergent_sub_gain hQ hR hP₂ hfix₂ hdet)

/-! ### Convergence from every positive semidefinite matrix -/

-- The update is monotone in the quadratic-form order on positive semidefinite matrices.
theorem quad_riccatiMap_le_of_le (hR : R.PosDef) {M₁ M₂ : Matrix σ σ ℝ} (h₁ : M₁.PosSemidef)
    (h₂ : M₂.PosSemidef) (h : ∀ y, y ⬝ᵥ (M₁ *ᵥ y) ≤ y ⬝ᵥ (M₂ *ᵥ y)) (x : σ → ℝ) :
    x ⬝ᵥ (riccatiMap A B Q R M₁ *ᵥ x) ≤ x ⬝ᵥ (riccatiMap A B Q R M₂ *ᵥ x) := by
  have hRT := transpose_eq_of_posSemidef hR.posSemidef
  calc x ⬝ᵥ (riccatiMap A B Q R M₁ *ᵥ x) ≤
        bellmanCost A B Q R M₁ x (-(riccatiGain A B R M₂ *ᵥ x)) :=
        bellmanCost_ge (transpose_eq_of_posSemidef h₁) hRT (posDef_add_of_posSemidef hR h₁) x _
    _ ≤ bellmanCost A B Q R M₂ x (-(riccatiGain A B R M₂ *ᵥ x)) := by
        unfold bellmanCost
        linarith [h (A *ᵥ x + B *ᵥ -(riccatiGain A B R M₂ *ᵥ x))]
    _ = _ := bellmanCost_neg_gain (transpose_eq_of_posSemidef h₂) hRT
        (isUnit_det_of_posSemidef hR h₂) x

-- The iterates from a positive semidefinite matrix dominate those from zero.
theorem quad_riccatiCostToGo_zero_le (hQ : Q.PosSemidef) (hR : R.PosDef) {M₀ : Matrix σ σ ℝ}
    (hM₀ : M₀.PosSemidef) (k : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ (riccatiCostToGo A B Q R 0 k *ᵥ x) ≤ x ⬝ᵥ (riccatiCostToGo A B Q R M₀ k *ᵥ x) := by
  induction k generalizing x with
  | zero => simpa [riccatiCostToGo] using quad_nonneg hM₀ x
  | succ k ih =>
    exact quad_riccatiMap_le_of_le hR (riccatiCostToGo_posSemidef hQ hR Matrix.PosSemidef.zero k)
      (riccatiCostToGo_posSemidef hQ hR hM₀ k) ih x

-- An upper bound by the fixed gain at a positive semidefinite matrix `P`.
theorem quad_riccatiCostToGo_le [DecidableEq σ] (hQ : Q.PosSemidef) (hR : R.PosDef)
    (P : Matrix σ σ ℝ) {M₀ : Matrix σ σ ℝ} (hM₀ : M₀.PosSemidef) (k : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ (riccatiCostToGo A B Q R M₀ k *ᵥ x) ≤
      ((A - B * riccatiGain A B R P) ^ k *ᵥ x) ⬝ᵥ
          (M₀ *ᵥ ((A - B * riccatiGain A B R P) ^ k *ᵥ x)) +
        ∑ j ∈ Finset.range k, ((A - B * riccatiGain A B R P) ^ j *ᵥ x) ⬝ᵥ
          ((Q + (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P) *ᵥ
            ((A - B * riccatiGain A B R P) ^ j *ᵥ x)) := by
  set K := riccatiGain A B R P
  set Φ := A - B * K with hΦ
  set W := Q + Kᵀ * R * K with hW
  have hRT := transpose_eq_of_posSemidef hR.posSemidef
  have hstep : ∀ M : Matrix σ σ ℝ, M.PosSemidef → ∀ y, y ⬝ᵥ (riccatiMap A B Q R M *ᵥ y) ≤
      y ⬝ᵥ (W *ᵥ y) + (Φ *ᵥ y) ⬝ᵥ (M *ᵥ (Φ *ᵥ y)) := by
    intro M hM y
    have h := bellmanCost_ge (A := A) (B := B) (Q := Q) (transpose_eq_of_posSemidef hM) hRT
      (posDef_add_of_posSemidef (B := B) hR hM) y (-(K *ᵥ y))
    have hAx : A *ᵥ y + B *ᵥ -(K *ᵥ y) = Φ *ᵥ y := by
      rw [Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
    unfold bellmanCost at h
    rw [hAx] at h
    have hWy : y ⬝ᵥ (W *ᵥ y) = y ⬝ᵥ (Q *ᵥ y) + (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y)) := by
      rw [hW, Matrix.add_mulVec, dotProduct_add, quad_transpose_mul]
    have hneg : (-(K *ᵥ y)) ⬝ᵥ (R *ᵥ -(K *ᵥ y)) = (K *ᵥ y) ⬝ᵥ (R *ᵥ (K *ᵥ y)) := by
      rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    linarith
  induction k generalizing x with
  | zero => simp [riccatiCostToGo]
  | succ k ih =>
    have h1 := hstep _ (riccatiCostToGo_posSemidef (A := A) (B := B) hQ hR hM₀ k) x
    have h2 := ih (Φ *ᵥ x)
    have hpow : ∀ j : ℕ, Φ ^ j *ᵥ (Φ *ᵥ x) = Φ ^ (j + 1) *ᵥ x := fun j => by
      rw [Matrix.mulVec_mulVec, ← pow_succ]
    simp only [hpow] at h2
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Matrix.one_mulVec]
    change x ⬝ᵥ (riccatiMap A B Q R (riccatiCostToGo A B Q R M₀ k) *ᵥ x) ≤ _
    linarith

-- At a positive semidefinite fixed point, the Lyapunov expansion of its quadratic form.
theorem quad_eq_lyapunov_sum [DecidableEq σ] (hR : R.PosDef) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B Q R P = P) (k : ℕ) (x : σ → ℝ) :
    x ⬝ᵥ (P *ᵥ x) =
      ((A - B * riccatiGain A B R P) ^ k *ᵥ x) ⬝ᵥ
          (P *ᵥ ((A - B * riccatiGain A B R P) ^ k *ᵥ x)) +
        ∑ j ∈ Finset.range k, ((A - B * riccatiGain A B R P) ^ j *ᵥ x) ⬝ᵥ
          ((Q + (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P) *ᵥ
            ((A - B * riccatiGain A B R P) ^ j *ᵥ x)) := by
  have hly := eq_lyapunov_of_fixed hR hP hfix
  set K := riccatiGain A B R P
  set Φ := A - B * K
  set W := Q + Kᵀ * R * K with hW
  have hstep : ∀ y, y ⬝ᵥ (P *ᵥ y) = (Φ *ᵥ y) ⬝ᵥ (P *ᵥ (Φ *ᵥ y)) + y ⬝ᵥ (W *ᵥ y) := by
    intro y
    conv_lhs => rw [hly]
    rw [hW, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_add, quad_transpose_mul]
    ring
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [hstep x, ih (Φ *ᵥ x), Finset.sum_range_succ']
    simp only [Matrix.mulVec_mulVec, ← pow_succ, pow_zero, Matrix.one_mulVec]
    ring

-- Along the powers of a convergent matrix, quadratic forms tend to zero.
theorem tendsto_quad_pow [DecidableEq σ] {X : Matrix σ σ ℝ} (hX : IsConvergent X)
    (M : Matrix σ σ ℝ) (x : σ → ℝ) :
    Tendsto (fun k : ℕ => (X ^ k *ᵥ x) ⬝ᵥ (M *ᵥ (X ^ k *ᵥ x))) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => X ^ k *ᵥ x) atTop (𝓝 0) := by
    have hcont : Continuous fun N : Matrix σ σ ℝ => N *ᵥ x :=
      continuous_id.matrix_mulVec continuous_const
    have := (hcont.tendsto 0).comp hX.tendsto_pow
    rw [Matrix.zero_mulVec] at this
    exact this
  have hc : Continuous fun y : σ → ℝ => y ⬝ᵥ (M *ᵥ y) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have := (hc.tendsto 0).comp h
  rw [Matrix.mulVec_zero, dotProduct_zero] at this
  exact this

omit [Fintype ι] [DecidableEq ι] in
-- Symmetric matrices whose quadratic forms converge, converge.
theorem tendsto_of_tendsto_quad {M : ℕ → Matrix σ σ ℝ} {P : Matrix σ σ ℝ}
    (hM : ∀ k, (M k)ᵀ = M k) (hP : Pᵀ = P)
    (h : ∀ x, Tendsto (fun k => x ⬝ᵥ (M k *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (P *ᵥ x)))) :
    Tendsto M atTop (𝓝 P) := by
  classical
  let e : σ → σ → ℝ := fun i => Pi.single i 1
  have hpol : ∀ N : Matrix σ σ ℝ, Nᵀ = N → ∀ i j, N i j =
      ((e i + e j) ⬝ᵥ (N *ᵥ (e i + e j)) - e i ⬝ᵥ (N *ᵥ e i) - e j ⬝ᵥ (N *ᵥ e j)) / 2 := by
    intro N hN i j
    simp only [e, Matrix.mulVec_add, add_dotProduct, dotProduct_add, mulVec_single_one,
      single_one_dotProduct, col_apply]
    rw [show N j i = N i j from congrFun (congrFun hN i) j]
    ring
  have key : Tendsto (fun k => (fun i j => M k i j : σ → σ → ℝ)) atTop
      (𝓝 (fun i j => P i j)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [hpol P hP i j]
    simp only [hpol (M _) (hM _) i j]
    exact (((h _).sub (h _)).sub (h _)).div_const 2
  exact key

-- Under detectability, the iterates from every positive semidefinite matrix converge to the
-- limit `P` of the iterates from zero.
theorem tendsto_riccatiCostToGo [DecidableEq σ] {κ : Type*} [Fintype κ] {C : Matrix κ σ ℝ}
    (hQC : Q = Cᵀ * C) (hR : R.PosDef) (hdet : IsDetectable C A) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B Q R P = P)
    (hlim0 : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) {M₀ : Matrix σ σ ℝ}
    (hM₀ : M₀.PosSemidef) : Tendsto (riccatiCostToGo A B Q R M₀) atTop (𝓝 P) := by
  have hQ : Q.PosSemidef := hQC ▸ posSemidef_transpose_mul_self' C
  have hΦ := isConvergent_sub_gain hQC hR hP hfix hdet
  refine tendsto_of_tendsto_quad
    (fun k => transpose_eq_of_posSemidef (riccatiCostToGo_posSemidef hQ hR hM₀ k))
    (transpose_eq_of_posSemidef hP) fun x => ?_
  have hlow : Tendsto (fun k => x ⬝ᵥ (riccatiCostToGo A B Q R 0 k *ᵥ x)) atTop
      (𝓝 (x ⬝ᵥ (P *ᵥ x))) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hlim0
  have hup := (tendsto_const_nhds (x := x ⬝ᵥ (P *ᵥ x))).add
    ((tendsto_quad_pow hΦ M₀ x).sub (tendsto_quad_pow hΦ P x))
  rw [sub_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun k => quad_riccatiCostToGo_zero_le hQ hR hM₀ k x) fun k => ?_
  have h1 := quad_riccatiCostToGo_le (A := A) (B := B) hQ hR P hM₀ k x
  have h2 := quad_eq_lyapunov_sum hR hP hfix k x
  linarith

end CSLibExt.MachineLearning.LinearQuadraticRegulator
