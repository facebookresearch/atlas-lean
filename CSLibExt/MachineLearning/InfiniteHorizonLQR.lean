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

For the discrete-time linear system `x_{k+1} = A x_k + B u_k` with the cost
`J(x₀, u) = ∑_k (x_kᵀ Q x_k + u_kᵀ R u_k) ∈ [0, ∞]`, `Q = Cᵀ C` and `R` positive definite, with
`(A, B)` stabilizable and `(C, A)` detectable, and `P` the stabilizing solution of the algebraic
Riccati equation (`riccatiCostToGo_tendsto_stabilizing`) with gain `K`: every input of finite cost
satisfies `J(x₀, u) = x₀ᵀ P x₀ + ∑_k (u_k + K x_k)ᵀ (R + Bᵀ P B) (u_k + K x_k)`; the feedback
`u_k = -K x_k` attains `x₀ᵀ P x₀`; and a stabilizing feedback `u_k = -L x_k` costs `x₀ᵀ P_L x₀`,
where `P_L` is the Stein series, which dominates the Riccati iterates from zero and `P`.

## Main results

* `lqrInfiniteCost_stabilizing_feedback`: the three parts.

## Implementation notes

* The cost `lqrInfiniteCost` takes values in `ℝ≥0∞`, as a sum of `ENNReal.ofReal` of the stage
  costs, which are nonnegative.
* The boundary term `x_Nᵀ P x_N` of the completion of squares is bounded by the tail of the cost,
  as in the source's bound `x₀ᵀ Π(τ) x₀ ≤ J_∞(x₀, ω)`: `x_Nᵀ M_j x_N` is at most the cost of the
  shifted input over `j` steps (`main`'s `lqrCost_ge`), and `M_j → P`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Springer, 1998, Section 8.4, pp. 380–386.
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
-- The stage costs are nonnegative.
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
-- An input of finite cost has summable stage costs.
theorem summable_of_lqrInfiniteCost_lt_top {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) {x₀ : σ → ℝ}
    {u : ℕ → ι → ℝ} (h : lqrInfiniteCost A B Q R x₀ u < ⊤) :
    Summable (lqrStageCost A B Q R x₀ u) :=
  (ENNReal.summable_toReal h.ne).congr fun k =>
    ENNReal.toReal_ofReal (lqrStageCost_nonneg hQ hR x₀ u k)

omit [DecidableEq ι] in
-- For summable stage costs, the cost is their real sum.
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

-- The equality case: the cost equals `x₀ᵀ P x₀` exactly for the feedback input.
theorem lqrInfiniteCost_eq_iff {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B Q R P = P)
    (hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hJ : lqrInfiniteCost A B Q R x₀ u < ⊤) :
    lqrInfiniteCost A B Q R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) ↔
      ∀ k, u k = -(riccatiGain A B R P *ᵥ lqrState A B x₀ u k) := by
  have hS := posDef_add_of_posSemidef (B := B) hR hP
  rw [lqrInfiniteCost_eq_add hQ hR hP hfix hlim hJ]
  have key : ∀ T : ℝ≥0∞, ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) + T = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) ↔
      T = 0 := fun T => by
    constructor
    · intro h
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
    · intro h
      rw [h, add_zero]
  rw [key, tsum_eq_zero_iff]
  refine forall_congr' fun k => ?_
  rw [ENNReal.ofReal_eq_zero, ← add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    by_contra hne
    have := hS.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  · intro h
    rw [h, Matrix.mulVec_zero, dotProduct_zero]

/-! ### The Stein series -/

omit [Fintype ι] [DecidableEq ι] in
-- For convergent `Φ`, the Stein series converges.
theorem summable_steinSeries [DecidableEq σ] {Φ : Matrix σ σ ℝ} (hΦ : IsConvergent Φ)
    (W : Matrix σ σ ℝ) : Summable fun k : ℕ => Φᵀ ^ k * W * Φ ^ k := by
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ := hΦ.exists_abs_pow_le
  have hW : 0 ≤ ∑ a, ∑ b, |W a b| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _
  have hr2 : r ^ 2 < 1 := by nlinarith
  refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (pow_nonneg hr0 2) hr2).mul_left (C ^ 2 * ∑ a, ∑ b, |W a b|))
    fun k => ?_
  rw [Real.norm_eq_abs, ← transpose_pow]
  calc |((Φ ^ k)ᵀ * W * Φ ^ k) i j| = |∑ b, (∑ a, (Φ ^ k) a i * W a b) * (Φ ^ k) b j| := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ ≤ ∑ b, ∑ a, |(Φ ^ k) a i| * |W a b| * |(Φ ^ k) b j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        calc |∑ a, (Φ ^ k) a i * W a b| * |(Φ ^ k) b j| ≤
              (∑ a, |(Φ ^ k) a i * W a b|) * |(Φ ^ k) b j| :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ a, |(Φ ^ k) a i| * |W a b| * |(Φ ^ k) b j| := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by rw [abs_mul]
    _ ≤ ∑ b, ∑ a, C * r ^ k * |W a b| * (C * r ^ k) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hb k a i) (abs_nonneg _)) (hb k b j)
          (abs_nonneg _) (mul_nonneg (mul_nonneg hC (pow_nonneg hr0 k)) (abs_nonneg _))
    _ = C ^ 2 * ∑ a, ∑ b, |W a b| * (r ^ 2) ^ k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← pow_mul, mul_comm 2 k, pow_mul]
        ring
    _ = C ^ 2 * (∑ a, ∑ b, |W a b|) * (r ^ 2) ^ k := by
        rw [mul_assoc]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm

omit [Fintype ι] [DecidableEq ι] in
-- The Stein series solves `X = Φᵀ X Φ + W`.
theorem steinSeries_eq [DecidableEq σ] {Φ : Matrix σ σ ℝ} (hΦ : IsConvergent Φ)
    (W : Matrix σ σ ℝ) : steinSeries Φ W = Φᵀ * steinSeries Φ W * Φ + W := by
  have hs := summable_steinSeries hΦ W
  have hdef : steinSeries Φ W = ∑' k : ℕ, Φᵀ ^ k * W * Φ ^ k := rfl
  have h2 : ∑' k : ℕ, Φᵀ ^ (k + 1) * W * Φ ^ (k + 1) = Φᵀ * steinSeries Φ W * Φ := by
    rw [hdef, ← hs.tsum_mul_left Φᵀ, ← (hs.mul_left Φᵀ).tsum_mul_right Φ]
    refine tsum_congr fun k => ?_
    rw [pow_succ', pow_succ]
    simp only [Matrix.mul_assoc]
  calc steinSeries Φ W = Φᵀ ^ 0 * W * Φ ^ 0 + ∑' k : ℕ, Φᵀ ^ (k + 1) * W * Φ ^ (k + 1) := by
        rw [hdef]; exact hs.tsum_eq_zero_add
    _ = Φᵀ * steinSeries Φ W * Φ + W := by
        rw [h2]; simp [add_comm]

omit [Fintype ι] [DecidableEq ι] in
-- The Stein series is the only solution of `X = Φᵀ X Φ + W`.
theorem eq_steinSeries [DecidableEq σ] {Φ : Matrix σ σ ℝ} (hΦ : IsConvergent Φ)
    {W X : Matrix σ σ ℝ} (hX : X = Φᵀ * X * Φ + W) : X = steinSeries Φ W := by
  set D := X - steinSeries Φ W with hD
  have hstep : D = Φᵀ * D * Φ := by
    have h := steinSeries_eq hΦ W
    rw [hD, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hX, h]
    abel
  have hpow : ∀ k : ℕ, D = (Φ ^ k)ᵀ * D * Φ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc D = (Φ ^ k)ᵀ * D * Φ ^ k := ih
        _ = (Φ ^ k)ᵀ * (Φᵀ * D * Φ) * Φ ^ k := by rw [← hstep]
        _ = (Φ ^ (k + 1))ᵀ * D * Φ ^ (k + 1) := by
          rw [show (Φ ^ (k + 1))ᵀ = (Φ ^ k)ᵀ * Φᵀ by rw [pow_succ', transpose_mul],
            show Φ ^ (k + 1) = Φ * Φ ^ k from pow_succ' Φ k]
          simp only [Matrix.mul_assoc]
  have hlim : Tendsto (fun k : ℕ => (Φ ^ k)ᵀ * D * Φ ^ k) atTop
      (𝓝 ((0 : Matrix σ σ ℝ)ᵀ * D * 0)) :=
    ((((continuous_id.matrix_transpose).tendsto 0).comp hΦ.tendsto_pow).mul tendsto_const_nhds).mul
      hΦ.tendsto_pow
  have hconst : Tendsto (fun _ : ℕ => D) atTop (𝓝 ((0 : Matrix σ σ ℝ)ᵀ * D * 0)) :=
    hlim.congr fun k => (hpow k).symm
  have h0 := tendsto_nhds_unique tendsto_const_nhds hconst
  rw [Matrix.mul_zero] at h0
  exact sub_eq_zero.1 h0

omit [Fintype ι] [DecidableEq ι] in
-- For symmetric `W`, the Stein series is symmetric.
theorem transpose_steinSeries [DecidableEq σ] {Φ W : Matrix σ σ ℝ} (hW : Wᵀ = W) :
    (steinSeries Φ W)ᵀ = steinSeries Φ W := by
  change (∑' k : ℕ, Φᵀ ^ k * W * Φ ^ k)ᵀ = ∑' k : ℕ, Φᵀ ^ k * W * Φ ^ k
  rw [Matrix.transpose_tsum]
  refine tsum_congr fun k => ?_
  rw [transpose_mul, transpose_mul, hW, transpose_pow, transpose_pow, transpose_transpose,
    Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
-- Quadratic forms of the Stein series are the sums of the quadratic forms of its terms.
theorem hasSum_quad_steinSeries [DecidableEq σ] {Φ : Matrix σ σ ℝ} (hΦ : IsConvergent Φ)
    (W : Matrix σ σ ℝ) (x : σ → ℝ) :
    HasSum (fun k : ℕ => x ⬝ᵥ ((Φᵀ ^ k * W * Φ ^ k) *ᵥ x)) (x ⬝ᵥ (steinSeries Φ W *ᵥ x)) := by
  let g : Matrix σ σ ℝ →+ ℝ :=
    { toFun := fun M => x ⬝ᵥ (M *ᵥ x)
      map_zero' := by simp
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add] }
  have hg : Continuous g :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (summable_steinSeries hΦ W).hasSum.map g hg

/-! ### The feedback inputs -/

-- Part 2 of the page: the feedback `u_k = -K x_k` has finite cost `x₀ᵀ P x₀`.
theorem lqrInfiniteCost_of_feedback_gain [DecidableEq σ] {κ : Type*} [Fintype κ]
    {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {C : Matrix κ σ ℝ} {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (hdet : IsDetectable C A) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hfix : riccatiMap A B (Cᵀ * C) R P = P)
    (hlim : Tendsto (riccatiCostToGo A B (Cᵀ * C) R 0) atTop (𝓝 P)) {x₀ : σ → ℝ}
    {u : ℕ → ι → ℝ} (hu : ∀ k, u k = -(riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) :
    lqrInfiniteCost A B (Cᵀ * C) R x₀ u < ⊤ ∧
      lqrInfiniteCost A B (Cᵀ * C) R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  have hQ := psd_transpose_mul_self C
  have hΦ := isConvergent_sub_gain rfl hR hP hfix hdet
  have hs : Summable (lqrStageCost A B (Cᵀ * C) R x₀ u) :=
    (hasSum_quad_steinSeries hΦ (Cᵀ * C + (riccatiGain A B R P)ᵀ * R * riccatiGain A B R P)
      x₀).summable.congr fun k => (lqrStageCost_of_feedback hu k).symm
  have hJ : lqrInfiniteCost A B (Cᵀ * C) R x₀ u < ⊤ := by
    rw [lqrInfiniteCost_eq_ofReal_tsum hQ hR.posSemidef hs]
    exact ENNReal.ofReal_lt_top
  exact ⟨hJ, (lqrInfiniteCost_eq_iff hQ hR hP hfix hlim hJ).2 hu⟩

omit [DecidableEq ι] in
-- Part 3 of the page: a stabilizing feedback `u_k = -L x_k` costs the Stein series.
theorem lqrInfiniteCost_of_feedback [DecidableEq σ] {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {L : Matrix ι σ ℝ} (hL : IsConvergent (A - B * L)) {x₀ : σ → ℝ} {u : ℕ → ι → ℝ}
    (hu : ∀ k, u k = -(L *ᵥ lqrState A B x₀ u k)) :
    lqrInfiniteCost A B Q R x₀ u =
      ENNReal.ofReal (x₀ ⬝ᵥ (steinSeries (A - B * L) (Q + Lᵀ * R * L) *ᵥ x₀)) := by
  have h := hasSum_quad_steinSeries hL (Q + Lᵀ * R * L) x₀
  have hs : Summable (lqrStageCost A B Q R x₀ u) :=
    h.summable.congr fun k => (lqrStageCost_of_feedback hu k).symm
  rw [lqrInfiniteCost_eq_ofReal_tsum hQ hR hs, ← h.tsum_eq]
  exact congrArg ENNReal.ofReal (tsum_congr fun k => lqrStageCost_of_feedback hu k)

omit [Fintype ι] [DecidableEq ι] in
private theorem isHermitian_steinSeries [DecidableEq σ] {Φ W : Matrix σ σ ℝ} (hW : Wᵀ = W) :
    (steinSeries Φ W).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact transpose_steinSeries hW

-- The Riccati iterates from zero are dominated by the Stein series of a stabilizing gain.
theorem posSemidef_steinSeries_sub_riccatiCostToGo [DecidableEq σ] {A : Matrix σ σ ℝ}
    {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {L : Matrix ι σ ℝ} (hL : IsConvergent (A - B * L)) (N : ℕ) :
    (steinSeries (A - B * L) (Q + Lᵀ * R * L) - riccatiCostToGo A B Q R 0 N).PosSemidef := by
  have hW : (Q + Lᵀ * R * L)ᵀ = Q + Lᵀ * R * L :=
    transpose_eq_of_psd (hQ.add (psd_transpose_mul_mul hR.posSemidef L))
  have hM := riccatiCostToGo_posSemidef (A := A) (B := B) hQ hR Matrix.PosSemidef.zero N
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_steinSeries hW).sub hM.1)
    fun x => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  obtain ⟨u, hu⟩ := exists_feedback_input A B L x
  have h := hasSum_quad_steinSeries hL (Q + Lᵀ * R * L) x
  calc x ⬝ᵥ (riccatiCostToGo A B Q R 0 N *ᵥ x) ≤ lqrCost A B Q R 0 x u N :=
        lqrCost_ge hQ hR Matrix.PosSemidef.zero N x u
    _ = ∑ k ∈ Finset.range N,
          x ⬝ᵥ (((A - B * L)ᵀ ^ k * (Q + Lᵀ * R * L) * (A - B * L) ^ k) *ᵥ x) := by
        rw [lqrCost_zero_eq_sum]
        exact Finset.sum_congr rfl fun k _ => lqrStageCost_of_feedback hu k
    _ ≤ x ⬝ᵥ (steinSeries (A - B * L) (Q + Lᵀ * R * L) *ᵥ x) := by
        rw [← h.tsum_eq]
        exact h.summable.sum_le_tsum _ fun k _ =>
          (lqrStageCost_of_feedback hu k) ▸ lqrStageCost_nonneg hQ hR.posSemidef x u k

-- The limit of the iterates from zero is dominated by the Stein series of a stabilizing gain.
theorem posSemidef_steinSeries_sub [DecidableEq σ] {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ}
    {Q : Matrix σ σ ℝ} {R : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    {L : Matrix ι σ ℝ} (hL : IsConvergent (A - B * L)) {P : Matrix σ σ ℝ} (hP : P.PosSemidef)
    (hlim : Tendsto (riccatiCostToGo A B Q R 0) atTop (𝓝 P)) :
    (steinSeries (A - B * L) (Q + Lᵀ * R * L) - P).PosSemidef := by
  have hW : (Q + Lᵀ * R * L)ᵀ = Q + Lᵀ * R * L :=
    transpose_eq_of_psd (hQ.add (psd_transpose_mul_mul hR.posSemidef L))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_steinSeries hW).sub hP.1)
    fun x => ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  have hq : Tendsto (fun N => x ⬝ᵥ (riccatiCostToGo A B Q R 0 N *ᵥ x)) atTop
      (𝓝 (x ⬝ᵥ (P *ᵥ x))) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hlim
  refine le_of_tendsto' hq fun N => ?_
  have h := (posSemidef_steinSeries_sub_riccatiCostToGo hQ hR hL N).dotProduct_mulVec_nonneg x
  rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at h

/-! ### The theorem -/

/-- **Infinite-horizon optimality of the stabilizing Riccati feedback.** Let `A` be a real square
matrix, `B` and `C` real matrices with `B` having as many rows and `C` as many columns as `A`,
`Q = Cᵀ C`, and `R` positive definite, with `(A, B)` stabilizable (`IsStabilizable`) and `(C, A)`
detectable (`IsDetectable`). Let `P` be positive semidefinite with `P = 𝓡(P)`, where
`𝓡 = riccatiMap A B Q R` (under these hypotheses `P` is unique and stabilizing,
`riccatiCostToGo_tendsto_stabilizing`), and let `K = (R + Bᵀ P B)⁻¹ Bᵀ P A` (`riccatiGain A B R P`).
For an initial state `x₀` and an input sequence `u`, let `x_{k+1} = A x_k + B u_k`
(`lqrState A B x₀ u`) and `J(x₀, u) = ∑_k (x_kᵀ Q x_k + u_kᵀ R u_k) ∈ [0, ∞]`
(`lqrInfiniteCost A B Q R x₀ u`). Then:

1. for every input with `J(x₀, u) < ∞`,
   `J(x₀, u) = x₀ᵀ P x₀ + ∑_k (u_k + K x_k)ᵀ (R + Bᵀ P B) (u_k + K x_k)`, so `J(x₀, u) ≥ x₀ᵀ P x₀`,
   with equality if and only if `u_k = -K x_k` for every `k`;
2. the feedback input `u_k = -K x_k` (which exists) has finite cost, equal to `x₀ᵀ P x₀`;
3. if `A - B L` is convergent (`IsConvergent`), the series
   `P_L = ∑_k ((A - B L)ᵀ)^k (Q + Lᵀ R L) (A - B L)^k` (`steinSeries`) converges, and `P_L` is
   the only solution of the Stein equation `P_L = (A - B L)ᵀ P_L (A - B L) + Q + Lᵀ R L`; the
   feedback input `u_k = -L x_k` has cost `x₀ᵀ P_L x₀`; the Riccati iterates `M_N` from zero
   (`riccatiCostToGo A B Q R 0`) satisfy `M_N ⪯ P_L` for every `N`; and `P ⪯ P_L`.

Source: derived here, for the discrete-time infinite-horizon problem of E. D. Sontag,
*Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer, 1998
(the published version; the version read, the author's copy on sontaglab.org), Section 8.4,
Lemma/Exercise 8.4.4 (p. 385), which is stated there for controllable systems and left as an
exercise, with the proof of the continuous-time Theorem 41 (the bound (8.56), the completion of
squares and the uniqueness argument, pp. 382–384); item 3 is derived here. -/
theorem lqrInfiniteCost_stabilizing_feedback [DecidableEq σ] {κ : Type*} [Fintype κ]
    (A : Matrix σ σ ℝ) (B : Matrix σ ι ℝ) (C : Matrix κ σ ℝ) {R : Matrix ι ι ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hdet : IsDetectable C A) {P : Matrix σ σ ℝ}
    (hP : P.PosSemidef) (hfix : riccatiMap A B (Cᵀ * C) R P = P) :
    (∀ (x₀ : σ → ℝ) (u : ℕ → ι → ℝ), lqrInfiniteCost A B (Cᵀ * C) R x₀ u < ⊤ →
      lqrInfiniteCost A B (Cᵀ * C) R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) +
        ∑' k, ENNReal.ofReal ((u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k) ⬝ᵥ
          ((R + Bᵀ * P * B) *ᵥ (u k + riccatiGain A B R P *ᵥ lqrState A B x₀ u k))) ∧
      ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) ≤ lqrInfiniteCost A B (Cᵀ * C) R x₀ u ∧
      (lqrInfiniteCost A B (Cᵀ * C) R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀)) ↔
        ∀ k, u k = -(riccatiGain A B R P *ᵥ lqrState A B x₀ u k))) ∧
    (∀ x₀ : σ → ℝ, (∃ u : ℕ → ι → ℝ, ∀ k, u k = -(riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) ∧
      ∀ u : ℕ → ι → ℝ, (∀ k, u k = -(riccatiGain A B R P *ᵥ lqrState A B x₀ u k)) →
        lqrInfiniteCost A B (Cᵀ * C) R x₀ u < ⊤ ∧
          lqrInfiniteCost A B (Cᵀ * C) R x₀ u = ENNReal.ofReal (x₀ ⬝ᵥ (P *ᵥ x₀))) ∧
    ∀ L : Matrix ι σ ℝ, IsConvergent (A - B * L) →
      (Summable fun k : ℕ => (A - B * L)ᵀ ^ k * (Cᵀ * C + Lᵀ * R * L) * (A - B * L) ^ k) ∧
      steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L) =
        (A - B * L)ᵀ * steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L) * (A - B * L) +
          (Cᵀ * C + Lᵀ * R * L) ∧
      (∀ X : Matrix σ σ ℝ, X = (A - B * L)ᵀ * X * (A - B * L) + (Cᵀ * C + Lᵀ * R * L) →
        X = steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L)) ∧
      (∀ x₀ : σ → ℝ, (∃ u : ℕ → ι → ℝ, ∀ k, u k = -(L *ᵥ lqrState A B x₀ u k)) ∧
        ∀ u : ℕ → ι → ℝ, (∀ k, u k = -(L *ᵥ lqrState A B x₀ u k)) →
          lqrInfiniteCost A B (Cᵀ * C) R x₀ u =
            ENNReal.ofReal (x₀ ⬝ᵥ (steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L) *ᵥ x₀))) ∧
      (∀ N, (steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L) -
        riccatiCostToGo A B (Cᵀ * C) R 0 N).PosSemidef) ∧
      (steinSeries (A - B * L) (Cᵀ * C + Lᵀ * R * L) - P).PosSemidef := by
  have hQ := psd_transpose_mul_self C
  obtain ⟨P₀, hP₀, hfix₀, hlim₀⟩ :=
    exists_tendsto_riccatiCostToGo_zero (A := A) (B := B) hQ hR hstab
  have hlim : Tendsto (riccatiCostToGo A B (Cᵀ * C) R 0) atTop (𝓝 P) := by
    rwa [eq_of_fixed rfl hR hdet hP₀ hP hfix₀ hfix] at hlim₀
  refine ⟨fun x₀ u hJ => ?_, fun x₀ => ⟨exists_feedback_input A B _ x₀, fun u hu =>
    lqrInfiniteCost_of_feedback_gain hR hdet hP hfix hlim hu⟩, fun L hL =>
    ⟨summable_steinSeries hL _, steinSeries_eq hL _, fun X hX => eq_steinSeries hL hX,
      fun x₀ => ⟨exists_feedback_input A B L x₀, fun u hu =>
        lqrInfiniteCost_of_feedback hQ hR.posSemidef hL hu⟩,
      posSemidef_steinSeries_sub_riccatiCostToGo hQ hR hL,
      posSemidef_steinSeries_sub hQ hR hL hP hlim⟩⟩
  have h := lqrInfiniteCost_eq_add hQ hR hP hfix hlim hJ
  exact ⟨h, h ▸ le_self_add, lqrInfiniteCost_eq_iff hQ hR hP hfix hlim hJ⟩

end CSLibExt.MachineLearning.LinearQuadraticRegulator
