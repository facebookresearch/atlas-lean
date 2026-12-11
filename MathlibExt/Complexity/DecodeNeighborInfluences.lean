/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma geom_budget (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (k : ℕ) :
    (1-r)*(k:ℝ)*r^(k-1) ≤ 1 := by
  have sum : (1-r)*(∑ j ∈ range k, r^j) = 1-r^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ,mul_add,ih]; ring
  have lt := sum_le_sum (s := range k) (fun j h => pow_le_pow_of_le_one h0 h1
    (show j ≤ k-1 by have := mem_range.mp h; omega))
  simp only [sum_const,card_range,nsmul_eq_mul] at lt
  have h := mul_le_mul_of_nonneg_left lt (sub_nonneg.mpr h1); rw [sum] at h
  nlinarith [pow_nonneg h0 k]
private noncomputable def influence {n : ℕ} (r : ℝ) (c : Finset (Fin n) → ℝ) (i : Fin n) :=
  ∑ S : Finset (Fin n) with i ∈ S, r^(S.card-1)*c S^2
private lemma mass_bound {n : ℕ} (r : ℝ) (hr : r ∈ Set.Icc 0 1) (f : BoolCube n → ℝ)
    (hf : ∀ x, |f x| ≤ 1) : (∑ i, (1-r)*influence r (boolFourierCoeff n f) i) ≤ 1 := by
  let c := boolFourierCoeff n f
  have order (S : Finset (Fin n)) : (1-r)*((S.card:ℝ)*r^(S.card-1)*c S^2) ≤ c S^2 := by
    have e := mul_le_mul_of_nonneg_right (geom_budget r hr.1 hr.2 S.card) (sq_nonneg (c S))
    linarith
  dsimp only [influence]; simp_rw [sum_filter,mul_sum]; rw [sum_comm]
  apply le_trans _ (show (∑ S, c S^2) ≤ 1 by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; exact expect_le univ_nonempty fun x _ => by
      nlinarith [sq_abs (f x),mul_nonneg (sub_nonneg.mpr (hf x))
        (add_nonneg (abs_nonneg (f x)) zero_le_one)])
  apply sum_le_sum; intro S _; simp only [mul_ite,mul_zero, ← sum_filter,sum_const,nsmul_eq_mul]
  simpa [mul_assoc,mul_left_comm,mul_comm,c] using order S

/-- **Decoding labels from stable influences of neighboring proof tables.**
Average uniformly over a finite left vertex set and a nonempty finite set of incident edge
indices. An empty left set gives zero for both the average score and the agreement rate. Each
edge specifies an endpoint in a finite right vertex set and a permutation carrying the $n>0$
left labels to right labels. Each right table takes real values in $[-1,1]$ on the uniform sign
cube. Choose any label at each left vertex and $0\le\rho<1$. Relabel neighboring parity
coefficients to the left alphabet and average them for each frequency, obtaining $a_S$. Define
the score of the chosen left label $i$ to be the sum over $S$ containing $i$ of
$\rho^{\max\{|S|-1,0\}}a_S^2$. There is a deterministic choice of one label per right vertex
whose edge agreement probability is at least $(1-\rho)$ times the average left score. Agreement
means the edge permutation takes the assigned left label to the assigned right label.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.30(d–g), p. 202, asks for the stable-influence decoding steps in
the proof of Theorem 7.40. The bipartite bound for fixed left labels with the displayed factor
and empty-left convention is proved here; no hardness result is asserted. -/
theorem decode_neighbor_influences {U V R : Type*} [Fintype U] [Fintype R]
    [Nonempty R] [Finite V] {n : ℕ} [NeZero n] (dst : U → R → V)
    (perm : U → R → Equiv.Perm (Fin n)) (f : V → BoolCube n → ℝ) (hf : ∀ v x, |f v x| ≤ 1)
    (left : U → Fin n) (ρ : ℝ) (hρ : ρ ∈ Set.Ico 0 1) :
    let a := fun u (S : Finset (Fin n)) => 𝔼 j, boolFourierCoeff n (f (dst u j))
      (S.map (perm u j).toEmbedding)
    let score := fun u => ∑ S : Finset (Fin n) with left u ∈ S, ρ^(S.card-1)*(a u S)^2
    ∃ right : V → Fin n, (1-ρ)*(𝔼 u, score u) ≤
      𝔼 u, 𝔼 j, if perm u j (left u) = right (dst u j) then (1:ℝ) else 0 := by
  classical
  let := Fintype.ofFinite V
  intro a score
  let I v i := influence ρ (boolFourierCoeff n (f v)) i
  let weight v i := (1-ρ)*I v i
  have total v : ∑ i, weight v i ≤ 1 := mass_bound _ ⟨hρ.1,hρ.2.le⟩ _ (hf v)
  have trans (u j) : (∑ S : Finset (Fin n) with left u ∈ S,
      ρ^(S.card-1) * (boolFourierCoeff n (f (dst u j)) (S.map (perm u j).toEmbedding))^2) =
      I (dst u j) (perm u j (left u)) := by
    dsimp only [I,influence]; apply sum_equiv (perm u j).finsetCongr
    · intro S; simp [Equiv.finsetCongr_apply]
    · intro S _; simp [Equiv.finsetCongr_apply]
  have jensen (u S) : (a u S)^2 ≤ 𝔼 j, (boolFourierCoeff n (f (dst u j))
      (S.map (perm u j).toEmbedding))^2 := by
    let z j := boolFourierCoeff n (f (dst u j)) (S.map (perm u j).toEmbedding)
    have e := expect_nonneg (s := univ) (fun j _ => sq_nonneg (z j-a u S))
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib, ← expect_mul, ← mul_expect,
      Fintype.expect_const] at e; change (𝔼 j, z j)^2 ≤ 𝔼 j, z j^2; dsimp [a] at e; nlinarith
  have row u : (1-ρ)*score u ≤ 𝔼 j, weight (dst u j) (perm u j (left u)) := by
    dsimp only [weight]; rw [← mul_expect]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hρ.2.le)
    dsimp only [score]; apply (sum_le_sum (s := univ.filter (fun S : Finset (Fin n) => left u ∈ S))
      (fun S _ => mul_le_mul_of_nonneg_left (jensen u S) (pow_nonneg hρ.1 _))).trans_eq
    simp_rw [mul_expect]; rw [← expect_sum_comm]; simp_rw [trans]
  let edges (v : V) (i : Fin n) :=
    𝔼 u, 𝔼 j, if dst u j = v ∧ perm u j (left u) = i then (1:ℝ) else 0
  have non v i : 0 ≤ edges v i :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split <;> norm_num
  have pick (v : V) : ∃ i, ∀ l, edges v l ≤ edges v i := by
    obtain ⟨i,_,hi⟩ := univ.exists_max_image (edges v) univ_nonempty
    exact ⟨i,fun l => hi l (mem_univ l)⟩
  choose right best using pick; refine ⟨right,?_⟩
  have wp v i : 0 ≤ weight v i := by
    dsimp only [weight,I,influence]; apply mul_nonneg (sub_nonneg.mpr hρ.2.le)
    exact sum_nonneg fun S _ => mul_nonneg (pow_nonneg hρ.1 _) (sq_nonneg _)
  have charge v : (∑ i, weight v i * edges v i) ≤ edges v (right v) := by
    apply (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (best v i) (wp v i)).trans
    rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right (total v) (non v _)
  rw [mul_expect]; apply (expect_le_expect (s := univ) fun u _ => row u).trans
  calc _ = ∑ v, ∑ i, weight v i * edges v i := by
             dsimp only [edges]; simp_rw [mul_expect, ← expect_sum_comm]
             apply expect_congr rfl; intro u _; apply expect_congr rfl; intro j _
             simp [ite_and,mul_ite]
       _ ≤ _ := sum_le_sum fun v _ => charge v
       _ = _ := by
         dsimp only [edges]; simp_rw [← expect_sum_comm]; apply expect_congr rfl; intro u _
         apply expect_congr rfl; intro j _; simp [ite_and]

end BooleanCube
