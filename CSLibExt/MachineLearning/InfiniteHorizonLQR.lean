/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RiccatiRecursionConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Infinite-horizon optimality of the stabilizing Riccati feedback

Work in progress.
-/

@[expose] public section

namespace CSLibExt.MachineLearning.LinearQuadraticRegulator

open Matrix Filter Topology
open scoped ENNReal

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]

/-! ### Costs -/

omit [DecidableEq ι] in
-- The stage cost `x_kᵀ Q x_k + u_kᵀ R u_k` of the input `u` from `x₀` at time `k`.
def lqrStageCost (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (Q : Matrix σ σ ℝ) (R : Matrix ι ι ℝ)
    (x₀ : σ → ℝ) (u : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  lqrState A B x₀ u k ⬝ᵥ (Q *ᵥ lqrState A B x₀ u k) + u k ⬝ᵥ (R *ᵥ u k)

omit [DecidableEq ι] in
-- The infinite-horizon cost `∑_k (x_kᵀ Q x_k + u_kᵀ R u_k) ∈ [0, ∞]` of the input `u` from `x₀`.
noncomputable def lqrInfiniteCost (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (Q : Matrix σ σ ℝ)
    (R : Matrix ι ι ℝ) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (lqrStageCost A B Q R x₀ u k)

-- The Stein series `∑_k (Φᵀ)^k W Φ^k`.
noncomputable def steinSeries [DecidableEq σ] (Φ W : Matrix σ σ ℝ) : Matrix σ σ ℝ :=
  ∑' k : ℕ, Φᵀ ^ k * W * Φ ^ k

/-! ### Matrix helpers -/

omit [Fintype ι] [DecidableEq ι] in
private theorem quadForm_nonneg {κ : Type*} [Fintype κ] {P : Matrix κ κ ℝ} (hP : P.PosSemidef)
    (x : κ → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  simpa using hP.dotProduct_mulVec_nonneg x

omit [Fintype ι] [DecidableEq ι] in
private theorem transpose_eq_of_psd {κ : Type*} {P : Matrix κ κ ℝ} (hP : P.PosSemidef) :
    Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hP.isHermitian

omit [Fintype ι] [DecidableEq ι] in
private theorem dotProduct_transpose_mulVec'' {κ τ : Type*} [Fintype κ] [Fintype τ]
    (C : Matrix κ τ ℝ) (v : τ → ℝ) (w : κ → ℝ) : v ⬝ᵥ (Cᵀ *ᵥ w) = (C *ᵥ v) ⬝ᵥ w := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

omit [Fintype ι] [DecidableEq ι] in
private theorem quadForm_transpose_mul {κ τ : Type*} [Fintype κ] [Fintype τ] (X : Matrix τ κ ℝ)
    (Y : Matrix τ τ ℝ) (y : κ → ℝ) :
    y ⬝ᵥ ((Xᵀ * Y * X) *ᵥ y) = (X *ᵥ y) ⬝ᵥ (Y *ᵥ (X *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec'']

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
private theorem psd_transpose_mul_mul {κ : Type*} [Fintype κ] {R : Matrix κ κ ℝ}
    (hR : R.PosSemidef) (L : Matrix κ σ ℝ) : (Lᵀ * R * L).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hR.conjTranspose_mul_mul_same L

omit [Fintype σ] [Fintype ι] [DecidableEq ι] in
private theorem psd_transpose_mul_self {κ : Type*} [Fintype κ] [Finite σ] (C : Matrix κ σ ℝ) :
    (Cᵀ * C).PosSemidef := by
  have := Fintype.ofFinite σ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec'']
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-! ### Trajectories -/

omit [DecidableEq ι] in
-- Restarting at time `N`: `x_{N+k}` is the state at time `k` from `x_N` under the shifted input.
theorem lqrState_add (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ)
    (N k : ℕ) :
    lqrState A B x₀ u (N + k) = lqrState A B (lqrState A B x₀ u N) (fun s => u (N + s)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change A *ᵥ lqrState A B x₀ u (N + k) + B *ᵥ u (N + k) = _
    rw [ih]
    rfl

omit [DecidableEq ι] in
-- With zero terminal cost, the finite-horizon cost is the sum of the stage costs.
theorem lqrCost_zero_eq_sum (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (Q : Matrix σ σ ℝ)
    (R : Matrix ι ι ℝ) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ) (T : ℕ) :
    lqrCost A B Q R 0 x₀ u T = ∑ k ∈ Finset.range T, lqrStageCost A B Q R x₀ u k := by
  simp [lqrCost, lqrStageCost]

omit [DecidableEq ι] in
theorem lqrStageCost_nonneg {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ)
    (k : ℕ) : 0 ≤ lqrStageCost A B Q R x₀ u k :=
  add_nonneg (quadForm_nonneg hQ _) (quadForm_nonneg hR _)

omit [DecidableEq ι] in
-- Under the feedback `u_k = -L x_k`, the states are `(A - B L)^k x₀`.
theorem lqrState_of_feedback [DecidableEq σ] {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {L : Matrix ι σ ℝ} {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hu : ∀ k, u k = -(L *ᵥ lqrState A B x₀ u k)) (k : ℕ) :
    lqrState A B x₀ u k = (A - B * L) ^ k *ᵥ x₀ := by
  induction k with
  | zero => simp [lqrState]
  | succ k ih =>
    change A *ᵥ lqrState A B x₀ u k + B *ᵥ u k = _
    rw [hu k, ih, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_neg,
      ← Matrix.mulVec_mulVec]
    abel

omit [DecidableEq ι] in
-- The feedback input `u_k = -L x_k` exists.
theorem exists_feedback_input (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ)
    (L : Matrix ι σ ℝ) (x₀ : σ → ℝ) :
    ∃ u : ℕ → ι → ℝ, ∀ k, u k = -(L *ᵥ lqrState A B x₀ u k) := by
  classical
  set u : ℕ → ι → ℝ := fun k => -(L *ᵥ ((A - B * L) ^ k *ᵥ x₀)) with hu
  have h : ∀ k, lqrState A B x₀ u k = (A - B * L) ^ k *ᵥ x₀ := by
    intro k
    induction k with
    | zero => simp [lqrState]
    | succ k ih =>
      change A *ᵥ lqrState A B x₀ u k + B *ᵥ u k = _
      rw [ih, hu, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_neg,
        ← Matrix.mulVec_mulVec]
      abel
  exact ⟨u, fun k => by rw [h k]⟩

omit [DecidableEq ι] in
-- Under the feedback `u_k = -L x_k`, the stage cost is `x_kᵀ (Q + Lᵀ R L) x_k`.
theorem lqrStageCost_of_feedback [DecidableEq σ] {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} {L : Matrix ι σ ℝ} {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hu : ∀ k, u k = -(L *ᵥ lqrState A B x₀ u k)) (k : ℕ) :
    lqrStageCost A B Q R x₀ u k =
      x₀ ⬝ᵥ ((((A - B * L)ᵀ) ^ k * (Q + Lᵀ * R * L) * (A - B * L) ^ k) *ᵥ x₀) := by
  rw [← transpose_pow, quadForm_transpose_mul, ← lqrState_of_feedback hu k, lqrStageCost, hu k,
    Matrix.add_mulVec, dotProduct_add, quadForm_transpose_mul, Matrix.mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-! ### The completion of squares along a trajectory -/

-- At a positive semidefinite fixed point `P` of the update, with `K = K(P)`:
-- `x_kᵀ Q x_k + u_kᵀ R u_k + x_{k+1}ᵀ P x_{k+1} = x_kᵀ P x_k + (u_k + K x_k)ᵀ S (u_k + K x_k)`.
theorem lqrStageCost_add_quad_succ {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B Q R P = P) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ) (k : ℕ) :
    lqrStageCost A B Q R x₀ u k +
        lqrState A B x₀ u (k + 1) ⬝ᵥ (P *ᵥ lqrState A B x₀ u (k + 1)) =
      lqrState A B x₀ u k ⬝ᵥ (P *ᵥ lqrState A B x₀ u k) +
        (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
          ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) := by
  have hPT := transpose_eq_of_psd hP
  have hRT := transpose_eq_of_psd hR.posSemidef
  have hS := isUnit_det_of_posSemidef (B := B) hR hP
  have h1 := bellmanCost_eq_add (A := A) (Q := Q) hPT hRT hS (lqrState A B x₀ u k) (u k)
  rw [bellmanCost_neg_gain hPT hRT hS, hfix] at h1
  unfold bellmanCost at h1
  change lqrState A B x₀ u k ⬝ᵥ (Q *ᵥ lqrState A B x₀ u k) + u k ⬝ᵥ (R *ᵥ u k) +
    (A *ᵥ lqrState A B x₀ u k + B *ᵥ u k) ⬝ᵥ (P *ᵥ (A *ᵥ lqrState A B x₀ u k + B *ᵥ u k)) = _
  linarith

-- Summed over `k < N`.
theorem sum_lqrStageCost_eq {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hR : R.PosDef) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B Q R P = P) (x₀ : σ → ℝ) (u : ℕ → ι → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, lqrStageCost A B Q R x₀ u k =
      x₀ ⬝ᵥ (P *ᵥ x₀) - lqrState A B x₀ u N ⬝ᵥ (P *ᵥ lqrState A B x₀ u N) +
        ∑ k ∈ Finset.range N, (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
          ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) := by
  induction N with
  | zero => simp [lqrState]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have := lqrStageCost_add_quad_succ hR hP hfix x₀ u N
    linarith

/-! ### The value bound -/

-- If the iterates from zero converge to `P`, then along an input of finite cost
-- `x_Nᵀ P x_N ≤ ∑_{k ≥ N} (x_kᵀ Q x_k + u_kᵀ R u_k)`.
theorem quad_lqrState_le_tsum {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) {P : Matrix σ σ ℝ}
    (hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hs : Summable (lqrStageCost A B Q R x₀ u)) (N : ℕ) :
    lqrState A B x₀ u N ⬝ᵥ (P *ᵥ lqrState A B x₀ u N) ≤
      ∑' k, lqrStageCost A B Q R x₀ u (k + N) := by
  set y := lqrState A B x₀ u N with hy
  have hq : Tendsto (fun j => y ⬝ᵥ (riccatiCostToGo A B Q R 0 j *ᵥ y)) atTop
      (𝓝 (y ⬝ᵥ (P *ᵥ y))) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hlim
  refine le_of_tendsto' hq fun j => ?_
  have h1 := lqrCost_ge (A := A) (B := B) hQ hR Matrix.PosSemidef.zero j y (fun s => u (N + s))
  rw [lqrCost_zero_eq_sum] at h1
  refine h1.trans ?_
  have hshift : ∀ k, lqrStageCost A B Q R y (fun s => u (N + s)) k =
      lqrStageCost A B Q R x₀ u (k + N) := by
    intro k
    rw [lqrStageCost, lqrStageCost, hy, ← lqrState_add, Nat.add_comm N k]
  simp only [hshift]
  exact ((summable_nat_add_iff N).2 hs).sum_le_tsum _ fun k _ =>
    lqrStageCost_nonneg hQ hR.posSemidef x₀ u (k + N)

/-! ### Optimality on the finite-cost inputs -/

omit [DecidableEq ι] in
theorem summable_of_lqrInfiniteCost_lt_top {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) {x₀ : σ → ℝ}
    {u : ℕ → ι → ℝ} (h : lqrInfiniteCost A B Q R x₀ u < ⊤) :
    Summable (lqrStageCost A B Q R x₀ u) :=
  (ENNReal.summable_toReal h.ne).congr fun k =>
    ENNReal.toReal_ofReal (lqrStageCost_nonneg hQ hR x₀ u k)

omit [DecidableEq ι] in
theorem lqrInfiniteCost_eq_ofReal_tsum {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) {x₀ : σ → ℝ}
    {u : ℕ → ι → ℝ} (hs : Summable (lqrStageCost A B Q R x₀ u)) :
    lqrInfiniteCost A B Q R x₀ u = ENNReal.ofReal (∑' k, lqrStageCost A B Q R x₀ u k) :=
  (ENNReal.ofReal_tsum_of_nonneg (lqrStageCost_nonneg hQ hR x₀ u) hs).symm

-- The cost identity on the finite-cost inputs, in real numbers.
theorem hasSum_completion {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B Q R P = P)
    (hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hs : Summable (lqrStageCost A B Q R x₀ u)) :
    HasSum (fun k => (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k)))
      (∑' k, lqrStageCost A B Q R x₀ u k - x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  have hS := posDef_add_of_posSemidef (B := B) hR hP
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => quadForm_nonneg hS.posSemidef _]
  have htel : ∀ N, ∑ k ∈ Finset.range N, (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) =
      ∑ k ∈ Finset.range N, lqrStageCost A B Q R x₀ u k - x₀ ⬝ᵥ (P *ᵥ x₀) +
        lqrState A B x₀ u N ⬝ᵥ (P *ᵥ lqrState A B x₀ u N) := by
    intro N
    have := sum_lqrStageCost_eq hR hP hfix x₀ u N
    linarith
  simp only [htel]
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N => lqrState A B x₀ u N ⬝ᵥ (P *ᵥ lqrState A B x₀ u N)) atTop (𝓝 0) :=
    squeeze_zero (fun N => quadForm_nonneg hP _) (fun N => quad_lqrState_le_tsum hQ hR hlim hs N)
      (tendsto_sum_nat_add _)
  simpa using (h1.sub_const (x₀ ⬝ᵥ (P *ᵥ x₀))).add h2

-- Part 1 of the page, given the convergence of the iterates from zero to `P`.
theorem lqrInfiniteCost_eq_add {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B Q R P = P)
    (hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hJ : lqrInfiniteCost A B Q R x₀ u < ⊤) :
    lqrInfiniteCost A B Q R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) +
      ∑' k, ENNReal.ofReal ((u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k))) := by
  have hs := summable_of_lqrInfiniteCost_lt_top hQ hR.posSemidef hJ
  have hS := posDef_add_of_posSemidef (B := B) hR hP
  have hd := hasSum_completion hQ hR hP hfix hlim hs
  have hd0 : 0 ≤ ∑' k, lqrStageCost A B Q R x₀ u k - x₀ ⬝ᵥ (P *ᵥ x₀) :=
    hd.nonneg fun k => quadForm_nonneg hS.posSemidef _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => quadForm_nonneg hS.posSemidef _) hd.summable,
    hd.tsum_eq, ← ENNReal.ofReal_add (quadForm_nonneg hP x₀) hd0, add_sub_cancel,
    lqrInfiniteCost_eq_ofReal_tsum hQ hR.posSemidef hs]

end CSLibExt.MachineLearning.LinearQuadraticRegulator
