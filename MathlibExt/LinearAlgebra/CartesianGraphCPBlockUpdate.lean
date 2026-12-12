/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletion
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A multiplicative block update for graph-regularized tensor completion -/

open Matrix Finset

namespace CartesianGraphCPCompletion

noncomputable section

variable {p y x r : ℕ}

private abbrev flat (A : Factor p r) : Fin p × Fin r → ℝ := fun i => A i.1 i.2

-- Column (a,k) is the variation of the reconstructed tensor in that factor entry.
private def design (B : Factor y r) (C : Factor x r) :
    Matrix (Vertex p y x) (Fin p × Fin r) ℝ :=
  of fun u i => if u.2.2 = i.1 then C u.1 i.2 * B u.2.1 i.2 else 0

private lemma design_fit (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    design B C *ᵥ flat A = fit A B C := by
  classical
  ext u
  simp [mulVec, dotProduct, design, flat, fit, Fintype.sum_prod_type, sum_ite_irrel,
    mul_comm, mul_left_comm]

private def axisSum (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
    (Kx : Matrix (Fin x) (Fin x) ℝ) : Matrix (Vertex p y x) (Vertex p y x) ℝ :=
  of fun u v => (if u.2 = v.2 then Kx u.1 v.1 else 0) +
    (if u.1 = v.1 ∧ u.2.2 = v.2.2 then Ky u.2.1 v.2.1 else 0) +
    (if u.1 = v.1 ∧ u.2.1 = v.2.1 then Kp u.2.2 v.2.2 else 0)

open Classical in
private lemma degree_axis (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) : (Gx □ (Gy □ Gp)).degMatrix ℝ =
      axisSum (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ) := by
  classical
  ext ⟨i,j,k⟩ ⟨a,b,c⟩
  by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = c <;>
    simp [SimpleGraph.degMatrix, axisSum, diagonal_apply, hi, hj, hk,
      SimpleGraph.degree_boxProd, Prod.mk.injEq]
  ring

open Classical in
private lemma adjacency_axis (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) : (Gx □ (Gy □ Gp)).adjMatrix ℝ =
      axisSum (Gp.adjMatrix ℝ) (Gy.adjMatrix ℝ) (Gx.adjMatrix ℝ) := by
  classical
  ext ⟨i,j,k⟩ ⟨a,b,c⟩
  by_cases hi : i = a <;> by_cases hj : j = b <;> by_cases hk : k = c <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, axisSum,
      hi, hj, hk, Prod.mk.injEq]

private lemma axis_mulVec (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
    (Kx : Matrix (Fin x) (Fin x) ℝ) (v : Vertex p y x → ℝ) (i j k) :
    (axisSum Kp Ky Kx *ᵥ v) (i,j,k) = (∑ a, Kx i a * v (a,j,k)) +
      (∑ b, Ky j b * v (i,b,k)) + ∑ c, Kp k c * v (i,j,c) := by
  classical
  simp [axisSum, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    add_mul, sum_add_distrib, ite_and, sum_ite_irrel]

private lemma adjoint_design (B : Factor y r) (C : Factor x r) (v : Vertex p y x → ℝ)
    (a : Fin p) (k : Fin r) : ((design B C)ᵀ *ᵥ v) (a,k) =
      ∑ i, ∑ j, C i k * B j k * v (i,j,a) := by
  classical
  simp [mulVec, dotProduct, design, Fintype.sum_prod_type, transpose_apply, ite_mul]

private lemma axis_fit (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
    (Kx : Matrix (Fin x) (Fin x) ℝ) (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    axisSum Kp Ky Kx *ᵥ fit A B C = fit A B (Kx * C) + fit A (Ky * B) C + fit (Kp * A) B C := by
  funext ⟨i,j,k⟩
  rw [axis_mulVec]
  simp only [fit, Pi.add_apply, Matrix.mul_apply, sum_mul, mul_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    all_goals rw [sum_comm]; apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _; ring
  · rw [sum_comm]; apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _; ring

private lemma adjoint_fit (A : Factor p r) (B D : Factor y r) (C E : Factor x r) :
    (design B C)ᵀ *ᵥ fit A D E = flat (A * ((Eᵀ * C) ⊙ (Dᵀ * B))) := by
  funext ⟨a,k⟩
  rw [adjoint_design]
  simp only [flat, fit, Matrix.mul_apply, hadamard_apply, transpose_apply, mul_sum, sum_mul]
  calc
    _ = ∑ i, ∑ s, ∑ j, C i k * B j k * (A a s * D j s * E i s) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro s _; rw [sum_comm]; apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro i _; ring

private def graphAction (A : Factor p r) (B : Factor y r) (C : Factor x r)
    (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
    (Kx : Matrix (Fin x) (Fin x) ℝ) : Factor p r :=
  A * ((Cᵀ * C) ⊙ (Bᵀ * (Ky * B)) + (Bᵀ * B) ⊙ (Cᵀ * (Kx * C))) +
    (Kp * A) * ((Cᵀ * C) ⊙ (Bᵀ * B))

private lemma graph_action (A : Factor p r) (B : Factor y r) (C : Factor x r)
    (Kp : Matrix (Fin p) (Fin p) ℝ) {Ky : Matrix (Fin y) (Fin y) ℝ}
    {Kx : Matrix (Fin x) (Fin x) ℝ} (hy : Ky.IsSymm) (hx : Kx.IsSymm) :
    (design B C)ᵀ *ᵥ (axisSum Kp Ky Kx *ᵥ fit A B C) = flat (graphAction A B C Kp Ky Kx) := by
  rw [axis_fit, mulVec_add, mulVec_add, adjoint_fit, adjoint_fit, adjoint_fit]
  simp only [graphAction, transpose_mul, hy.eq, hx.eq, Matrix.mul_assoc, Matrix.mul_add]
  rw [hadamard_comm (Cᵀ * (Kx * C))]
  funext ⟨a,k⟩; simp only [flat, Matrix.add_apply, Pi.add_apply]; abel

private def masked {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (v : ι → ℝ) :=
  fun u => if u ∈ Ω then v u else 0

private lemma observed_action (Ω : Finset (Vertex p y x)) (B : Factor y r) (C : Factor x r)
    (v : Vertex p y x → ℝ) (a : Fin p) (k : Fin r) :
    ((design B C)ᵀ *ᵥ masked Ω v) (a,k) =
      ∑ u ∈ Ω, if u.2.2 = a then v u * C u.1 k * B u.2.1 k else 0 := by
  classical
  simp only [mulVec, dotProduct, masked, mul_ite, mul_zero, ← sum_filter]
  simp [design, mul_comm, mul_left_comm, sum_filter]

section Quadratic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def pairing (Ω : Finset ι) (v w : ι → ℝ) := ∑ u ∈ Ω, v u * w u

private lemma dot_mask (Ω : Finset ι) (v w : ι → ℝ) : v ⬝ᵥ masked Ω w = pairing Ω v w := by
  simp [dotProduct, masked, pairing, mul_ite]

open Classical in
private def loss (G : SimpleGraph ι) (Ω : Finset ι) (T : ι → ℝ) (μ : ℝ) (z : ι → ℝ) :=
  (∑ u ∈ Ω, (T u - z u) ^ 2) / 2 + μ * (z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) / 2)

omit [DecidableEq ι] in
private lemma gram_expand {L : Matrix ι ι ℝ} (hL : L.IsSymm) (z d : ι → ℝ) (t : ℝ) :
    (z + t • d) ⬝ᵥ (L *ᵥ (z + t • d)) = z ⬝ᵥ (L *ᵥ z) + 2 * t * (d ⬝ᵥ (L *ᵥ z)) +
      t ^ 2 * (d ⬝ᵥ (L *ᵥ d)) := by
  rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    hL.dotProduct_mulVec_comm (x := z) (y := d)]
  simp only [smul_eq_mul]; ring

open Classical in
private lemma loss_expand (G : SimpleGraph ι) (Ω : Finset ι) (T z d : ι → ℝ) (μ t : ℝ) :
    loss G Ω T μ (z + t • d) = loss G Ω T μ z +
      t * (d ⬝ᵥ (masked Ω z - masked Ω T + μ • (G.lapMatrix ℝ *ᵥ z))) +
      t ^ 2 * (pairing Ω d d + μ * (d ⬝ᵥ (G.lapMatrix ℝ *ᵥ d))) / 2 := by
  have hdata : (∑ u ∈ Ω, (T u - (z + t • d) u) ^ 2) = (∑ u ∈ Ω, (T u - z u) ^ 2) +
      2 * t * (pairing Ω d z - pairing Ω d T) + t ^ 2 * pairing Ω d d := by
    simp only [pairing, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro u _; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [loss, loss, hdata, gram_expand (G.isSymm_lapMatrix ℝ), dotProduct_add, dotProduct_sub,
    dot_mask, dot_mask, dotProduct_smul]; simp only [smul_eq_mul]; ring

private lemma line_derivative (f : ℝ → ℝ) (a b c : ℝ)
    (h : ∀ t, f t = a + t * b + t ^ 2 * c) : HasDerivAt f b 0 := by
  rw [show f = _ from funext h]
  convert ((hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const b)).add
    (((hasDerivAt_id 0).pow 2).mul_const c) using 1 <;> simp
  rfl

-- The graph quadratic form is at most twice its degree quadratic form, also for signed vectors.
open Classical in
private lemma graph_curvature (G : SimpleGraph ι) (v : ι → ℝ) :
    v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ 2 * (v ⬝ᵥ (G.degMatrix ℝ *ᵥ v)) := by
  have h : 0 ≤ v ⬝ᵥ ((G.degMatrix ℝ + G.adjMatrix ℝ) *ᵥ v) := by
    have hdeg : v ⬝ᵥ (G.degMatrix ℝ *ᵥ v) =
        ∑ i, ∑ j, if G.Adj i j then v i ^ 2 else 0 := by
      rw [SimpleGraph.dotProduct_mulVec_degMatrix]
      apply sum_congr rfl; intro i _
      rw [G.degree_eq_sum_if_adj (R := ℝ), sum_mul, sum_mul]
      apply sum_congr rfl; intro j _; split_ifs <;> ring
    have hadj : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) =
        ∑ i, ∑ j, if G.Adj i j then v i * v j else 0 := by
      simp [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, mul_sum, mul_ite, ite_mul]
    have hsq : 0 ≤ ∑ i, ∑ j, if G.Adj i j then (v i + v j) ^ 2 else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    have he : (∑ i, ∑ j, if G.Adj i j then (v i + v j) ^ 2 else 0) =
        (∑ i, ∑ j, if G.Adj i j then v i ^ 2 else 0) +
        2 * (∑ i, ∑ j, if G.Adj i j then v i * v j else 0) +
        ∑ i, ∑ j, if G.Adj i j then v j ^ 2 else 0 := by
      simp only [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; split_ifs <;> ring
    have hflip : (∑ i, ∑ j, if G.Adj i j then v j ^ 2 else 0) =
        ∑ i, ∑ j, if G.Adj i j then v i ^ 2 else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      rw [G.adj_comm]
    rw [he, hflip] at hsq
    rw [add_mulVec, dotProduct_add, hdeg, hadj]; linarith
  rw [SimpleGraph.lapMatrix, sub_mulVec, dotProduct_sub]
  rw [add_mulVec, dotProduct_add] at h; linarith

end Quadratic

section Descent

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

open Classical in
private def positivePart (G : SimpleGraph ι) (Ω : Finset ι) (μ : ℝ) (z : ι → ℝ) :=
  masked Ω z + μ • (G.degMatrix ℝ *ᵥ z)
open Classical in
private def negativePart (G : SimpleGraph ι) (Ω : Finset ι) (T : ι → ℝ) (μ : ℝ) (z : ι → ℝ) :=
  masked Ω T + μ • (G.adjMatrix ℝ *ᵥ z)

open Classical in
private lemma parts_sub (G : SimpleGraph ι) (Ω : Finset ι) (T z : ι → ℝ) (μ : ℝ) :
    positivePart G Ω μ z - negativePart G Ω T μ z =
      masked Ω z - masked Ω T + μ • (G.lapMatrix ℝ *ᵥ z) := by
  rw [SimpleGraph.lapMatrix, sub_mulVec, smul_sub]; unfold positivePart negativePart; abel

open Classical in
private lemma positive_weight (G : SimpleGraph ι) (Ω : Finset ι) (μ : ℝ) (z : ι → ℝ) (i : ι) :
    positivePart G Ω μ z i = ((if i ∈ Ω then 1 else 0) + μ * G.degree i) * z i := by
  simp only [positivePart, masked, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    SimpleGraph.degMatrix_mulVec_apply]; split_ifs <;> ring

open Classical in
private lemma curvature_bound (G : SimpleGraph ι) (Ω : Finset ι) (d : ι → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (pairing Ω d d + μ * (d ⬝ᵥ (G.lapMatrix ℝ *ᵥ d))) / 2 ≤
      ∑ i, ((if i ∈ Ω then 1 else 0) + μ * G.degree i) * (d i) ^ 2 := by
  have he : (∑ i, ((if i ∈ Ω then 1 else 0) + μ * G.degree i) * (d i) ^ 2) =
      pairing Ω d d + μ * (d ⬝ᵥ (G.degMatrix ℝ *ᵥ d)) := by
    rw [SimpleGraph.dotProduct_mulVec_degMatrix]
    simp [pairing, add_mul, ite_mul, sum_add_distrib, mul_sum, sq, mul_assoc]
  rw [he]
  have hn : 0 ≤ pairing Ω d d := sum_nonneg fun i _ => mul_self_nonneg _
  linarith [mul_le_mul_of_nonneg_left (graph_curvature G d) hμ]

-- The weighted Cauchy inequality bounds the cost of changing every coordinate at once.
omit [DecidableEq ι] in
private lemma design_curvature (S : Matrix ι κ ℝ) (hS : ∀ i j, 0 ≤ S i j) (a s : κ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * ((S *ᵥ (a * s)) i) ^ 2) ≤
      (fun k => a k * (s k) ^ 2) ⬝ᵥ (Sᵀ *ᵥ (w * (S *ᵥ a))) := by
  rw [dotProduct_transpose_mulVec]
  apply sum_le_sum; intro i _
  have hj : ((S *ᵥ (a * s)) i) ^ 2 ≤ (S *ᵥ a) i * (S *ᵥ (fun k => a k * s k ^ 2)) i := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun j _ => mul_nonneg (hS i j) (ha j)
    · exact fun j _ => mul_nonneg (hS i j) (mul_nonneg (ha j) (sq_nonneg _))
    · intro j _; simp only [Pi.mul_apply]; exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hj (hw i)).trans_eq (by simp only [Pi.mul_apply]; ring)

open Classical in
private lemma block_descent (G : SimpleGraph ι) (Ω : Finset ι) (T : ι → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (S : Matrix ι κ ℝ) (hS : ∀ i j, 0 ≤ S i j) (a : κ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (P N : κ → ℝ) (hP : P = Sᵀ *ᵥ positivePart G Ω μ (S *ᵥ a))
    (hN : N = Sᵀ *ᵥ negativePart G Ω T μ (S *ᵥ a)) (hp : ∀ j, 0 < P j) :
    loss G Ω T μ (S *ᵥ (fun j => a j * N j / P j)) ≤ loss G Ω T μ (S *ᵥ a) := by
  let s j := N j / P j - 1
  let z := S *ᵥ a
  let d := S *ᵥ (a * s)
  let w i : ℝ := (if i ∈ Ω then 1 else 0) + μ * G.degree i
  have hw i : 0 ≤ w i := by dsimp [w]; split_ifs <;> positivity
  have hstep : S *ᵥ (fun j => a j * N j / P j) = z + (1 : ℝ) • d := by
    rw [one_smul]; change _ = S *ᵥ a + S *ᵥ (a * s); rw [← mulVec_add]
    congr 1; funext j; simp only [s, Pi.add_apply, Pi.mul_apply]; ring
  have hgrad : d ⬝ᵥ (masked Ω z - masked Ω T + μ • (G.lapMatrix ℝ *ᵥ z)) =
      (a * s) ⬝ᵥ (P - N) := by
    rw [← parts_sub, hP, hN, ← mulVec_sub, dotProduct_transpose_mulVec, dotProduct_comm]
  have hwz : w * z = positivePart G Ω μ z := funext fun i => (positive_weight ..).symm
  have hb := (curvature_bound G Ω d hμ).trans (design_curvature S hS a s ha w hw)
  change _ ≤ _ ⬝ᵥ (Sᵀ *ᵥ (w * z)) at hb
  rw [hwz, ← hP] at hb
  have hcancel : (a * s) ⬝ᵥ (P - N) + (fun k => a k * (s k) ^ 2) ⬝ᵥ P = 0 := by
    rw [dotProduct, dotProduct, ← sum_add_distrib]; apply sum_eq_zero; intro j _
    simp only [s, Pi.mul_apply, Pi.sub_apply]; field_simp [(hp j).ne']; ring
  rw [hstep, loss_expand, hgrad]; simp only [one_mul, one_pow]; dsimp only [z] at *; linarith

end Descent

open Classical in
private lemma laplace_axis (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) : (Gx □ (Gy □ Gp)).lapMatrix ℝ =
      axisSum (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ) := by
  rw [SimpleGraph.lapMatrix, degree_axis, adjacency_axis]; ext ⟨i,j,k⟩ ⟨a,b,c⟩
  simp only [SimpleGraph.lapMatrix, axisSum, Matrix.sub_apply, of_apply, Prod.mk.injEq]
  split_ifs <;> ring

private lemma fit_perturb (A : Factor p r) (B : Factor y r) (C : Factor x r)
    (a : Fin p) (k : Fin r) (t : ℝ) :
    fit (A + single a k t) B C = fit A B C + t • (design B C).col (a,k) := by
  have h : flat (A + single a k t) = flat A + t • Pi.single (a,k) 1 := by
    funext ⟨b,l⟩; simp only [flat, Matrix.add_apply, Matrix.single_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]; split_ifs <;> simp_all
  rw [← design_fit, h, mulVec_add, mulVec_smul, design_fit, mulVec_single_one]

private lemma col_pair {ι κ : Type*} [Fintype ι] (S : Matrix ι κ ℝ) (k : κ) (v : ι → ℝ) :
    S.col k ⬝ᵥ v = (Sᵀ *ᵥ v) k := rfl

open Classical in
private lemma cp_energy_deriv (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) (A : Factor p r) (B : Factor y r) (C : Factor x r)
    (a : Fin p) (k : Fin r) : HasDerivAt
      (fun t : ℝ => energy (Gx □ (Gy □ Gp)) (fit (A + single a k t) B C) / 2)
      (graphAction A B C (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ) a k) 0 := by
  let G := Gx □ (Gy □ Gp)
  let z := fit A B C
  let d := (design B C).col (a,k)
  apply line_derivative _ (energy G z / 2) _ (d ⬝ᵥ (G.lapMatrix ℝ *ᵥ d) / 2)
  intro t
  rw [fit_perturb]; change (z + t • d) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (z + t • d)) / 2 = _
  rw [gram_expand (G.isSymm_lapMatrix ℝ)]
  have he : d ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) =
      graphAction A B C (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ) a k := by
    rw [col_pair, laplace_axis, graph_action A B C _ (Gy.isSymm_lapMatrix ℝ)
      (Gx.isSymm_lapMatrix ℝ)]
  rw [he]; unfold energy; ring

open Classical in
private lemma cp_loss_deriv (Gp : SimpleGraph (Fin p)) (Gy : SimpleGraph (Fin y))
    (Gx : SimpleGraph (Fin x)) (Ω : Finset (Vertex p y x)) (T : Vertex p y x → ℝ) (μ : ℝ)
    (A : Factor p r) (B : Factor y r) (C : Factor x r) (a : Fin p) (k : Fin r) :
    let G := Gx □ (Gy □ Gp)
    let z := fit A B C
    let S := design (p := p) B C
    HasDerivAt (fun t : ℝ => objective Gp Gy Gx Ω T μ (A + single a k t) B C)
      ((Sᵀ *ᵥ positivePart G Ω μ z) (a,k) - (Sᵀ *ᵥ negativePart G Ω T μ z) (a,k)) 0 := by
  intro G z S
  let d := S.col (a,k)
  apply line_derivative _ (loss G Ω T μ z) _ ((pairing Ω d d + μ * (d ⬝ᵥ (G.lapMatrix ℝ *ᵥ d))) / 2)
  intro t
  change loss G Ω T μ (fit (A + single a k t) B C) = _
  rw [fit_perturb, loss_expand, ← parts_sub, col_pair, mulVec_sub]
  simp only [Pi.sub_apply]; ring

open Classical in
/-- Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, the factor matrices, the observed entries and the regularization
weight $\mu$. The positive term `posPart` is the data term of the current fit plus $\mu$ times the
graph term built from the degree matrices, and the negative term `negPart` is the data term of the
observations plus $\mu$ times the graph term built from the adjacency matrices; the objective's
derivative along an entry is the positive term at that entry minus the negative term at that entry
(`cp_block_derivative_and_update`).

Assume the regularization weight, the observed data and all three factors are nonnegative.
At an entry where the positive term is strictly positive, multiply the current entry by the
negative term divided by the positive term. The result is nonnegative, and it equals the current
entry exactly when that entry times the objective's derivative along it is zero; this does not
assert dual feasibility at a zero entry. If the positive term is strictly positive at every
entry, updating the whole first-mode factor this way, with the other two factors held fixed,
cannot increase the objective. This declaration updates the first-mode factor $A$; the
corresponding rules for the other two factors, obtained by permuting the data, mask, graphs and
factors together, are not proved here. No update guarantee at a zero denominator, result for
another mode, or convergence claim is made here.

Source: The first-mode derivative, entry update and block descent statements are proved here. -/
public theorem cp_block_derivative_and_update (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) (Ω : Finset (Vertex p y x))
    (T : Vertex p y x → ℝ) (A : Factor p r) (B : Factor y r) (C : Factor x r) (μ : ℝ) :
    let z := fit A B C
    let J₂ (U : Factor p r) := energy (Gx □ (Gy □ Gp)) (fit U B C) / 2
    let J (U : Factor p r) := objective Gp Gy Gx Ω T μ U B C
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let graphPart (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
        (Kx : Matrix (Fin x) (Fin x) ℝ) :=
      A * (Φx ⊙ (Bᵀ * (Ky * B)) + Φy ⊙ (Cᵀ * (Kx * C))) + (Kp * A) * (Φx ⊙ Φy)
    let dataPart (v : Vertex p y x → ℝ) : Factor p r := Matrix.of fun a k =>
      ∑ u ∈ Ω, if u.2.2 = a then v u * C u.1 k * B u.2.1 k else 0
    let regGrad := graphPart (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ)
    let posPart := dataPart z + μ • graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ)
    let negPart := dataPart T + μ • graphPart (Gp.adjMatrix ℝ) (Gy.adjMatrix ℝ) (Gx.adjMatrix ℝ)
    let step : Factor p r := Matrix.of fun a k => A a k * negPart a k / posPart a k
    (∀ a k, HasDerivAt (fun t : ℝ => J₂ (A + Matrix.single a k t)) (regGrad a k) 0) ∧
      (∀ a k, HasDerivAt (fun t : ℝ => J (A + Matrix.single a k t))
        (posPart a k - negPart a k) 0) ∧
      (0 ≤ μ → (∀ u ∈ Ω, 0 ≤ T u) → (∀ a k, 0 ≤ A a k) → (∀ b k, 0 ≤ B b k) →
        (∀ c k, 0 ≤ C c k) →
        (∀ u, 0 ≤ z u) ∧ (∀ a k, 0 ≤ posPart a k ∧ 0 ≤ negPart a k) ∧
        (∀ a k, 0 < posPart a k → 0 ≤ step a k ∧
          (step a k = A a k ↔ A a k * deriv (fun t : ℝ => J (A + Matrix.single a k t)) 0 = 0)) ∧
        ((∀ a k, 0 < posPart a k) → J step ≤ J A)) := by
  intro z J₂ J Φy Φx graphPart dataPart regGrad posPart negPart step
  let G := Gx □ (Gy □ Gp)
  let S := design (p := p) B C
  have hP : flat posPart = Sᵀ *ᵥ positivePart G Ω μ z := by
    funext ⟨a,k⟩
    rw [positivePart, mulVec_add, mulVec_smul]
    change _ = ((design B C)ᵀ *ᵥ masked Ω z) (a,k) +
      μ * ((design B C)ᵀ *ᵥ (G.degMatrix ℝ *ᵥ z)) (a,k)
    rw [observed_action, degree_axis, graph_action A B C _ (Gy.isSymm_degMatrix ℝ)
      (Gx.isSymm_degMatrix ℝ)]; rfl
  have hN : flat negPart = Sᵀ *ᵥ negativePart G Ω T μ z := by
    funext ⟨a,k⟩
    rw [negativePart, mulVec_add, mulVec_smul]
    change _ = ((design B C)ᵀ *ᵥ masked Ω T) (a,k) +
      μ * ((design B C)ᵀ *ᵥ (G.adjMatrix ℝ *ᵥ z)) (a,k)
    rw [observed_action, adjacency_axis, graph_action A B C _ Gy.isSymm_adjMatrix
      Gx.isSymm_adjMatrix]; rfl
  have hder (a k) : HasDerivAt (fun t : ℝ => J (A + single a k t))
      (posPart a k - negPart a k) 0 := by
    have h := cp_loss_deriv Gp Gy Gx Ω T μ A B C a k
    change HasDerivAt _ ((Sᵀ *ᵥ positivePart G Ω μ z) (a,k) -
      (Sᵀ *ᵥ negativePart G Ω T μ z) (a,k)) 0 at h
    rwa [← hP, ← hN] at h
  refine ⟨cp_energy_deriv Gp Gy Gx A B C, hder, ?_⟩
  intro hμ hT hA hB hC
  have hS (u i) : 0 ≤ S u i := by
    dsimp [S, design]; split_ifs <;> first | exact mul_nonneg (hC ..) (hB ..) | exact le_rfl
  have hz (u) : 0 ≤ z u := sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hA ..) (hB ..)) (hC ..)
  have hpos (i) : 0 ≤ positivePart G Ω μ z i := by
    rw [positive_weight]; apply mul_nonneg _ (hz i); split_ifs <;> positivity
  have hneg (i) : 0 ≤ negativePart G Ω T μ z i := by
    have ht : 0 ≤ masked Ω T i := by simp only [masked]; split_ifs <;> first | exact hT i ‹_› | rfl
    apply add_nonneg ht (mul_nonneg hμ _)
    apply sum_nonneg; intro j _; apply mul_nonneg _ (hz j)
    simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hboth (a k) : 0 ≤ posPart a k ∧ 0 ≤ negPart a k := by
    change 0 ≤ flat posPart (a,k) ∧ 0 ≤ flat negPart (a,k)
    rw [hP, hN]; constructor
    · exact sum_nonneg fun u _ => mul_nonneg (hS u (a,k)) (hpos u)
    · exact sum_nonneg fun u _ => mul_nonneg (hS u (a,k)) (hneg u)
  refine ⟨hz, hboth, ?_, ?_⟩
  · intro a k hp
    change 0 ≤ A a k * negPart a k / posPart a k ∧ (A a k * negPart a k / posPart a k = A a k ↔ _)
    refine ⟨div_nonneg (mul_nonneg (hA ..) (hboth ..).2) hp.le, ?_⟩
    rw [div_eq_iff hp.ne', (hder a k).deriv, mul_sub, sub_eq_zero, eq_comm]
  · intro hp
    have h := block_descent G Ω T hμ S hS (flat A) (fun i => hA i.1 i.2)
      (flat posPart) (flat negPart) (by rw [design_fit]; exact hP)
      (by rw [design_fit]; exact hN) (fun i => hp i.1 i.2)
    change loss G Ω T μ (S *ᵥ flat step) ≤ loss G Ω T μ (S *ᵥ flat A) at h
    simp only [S, design_fit] at h
    exact h

end

end CartesianGraphCPCompletion
