/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def mon {A : Type*} {n : ℕ} (Z : Fin n → A → ℝ) (S : Finset (Fin n))
    (v : Fin n → A) := ∏ i ∈ S, Z i (v i)
private lemma orth {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (Z : Fin n → A → ℝ)
    (mean : ∀ i, (𝔼 a, Z i a) = 0) (unit : ∀ i, (𝔼 a, Z i a ^ 2) = 1)
    (S T : Finset (Fin n)) : (𝔼 v, mon Z S v * mon Z T v) = if S = T then 1 else 0 := by
  classical
  let b (U : Finset (Fin n)) i (a : A) := if i∈U then Z i a else 1
  have expn U v : mon Z U v = ∏ i, b U i (v i) := by simp [b,mon]
  let z i a := b S i a*b T i a
  have e i : (𝔼 a,z i a) = if (i∈S ↔ i∈T) then 1 else 0 := by
    by_cases s : i∈S <;> by_cases t : i∈T <;> simp [z,b,s,t, ← sq,mean,unit]
  simp_rw [expn, ← prod_mul_distrib]; change (𝔼 v : Fin n → A,∏ i,z i (v i))=_
  have split : (𝔼 v : Fin n → A,∏ i,z i (v i))=∏ i,𝔼 a,z i a := by
    simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib, ← Fintype.prod_sum,prod_const,
      card_univ,Fintype.card_fin,Fintype.card_fun,Nat.cast_pow]
  rw [split]; simp_rw [e]; by_cases st : S=T
  · simp [st]
  · obtain ⟨i,hi⟩ : ∃ i, ¬(i∈S ↔ i∈T) := by by_contra! h; exact st (Finset.ext h)
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]; simp [st]

private lemma tail_error {A : Type*} [Fintype A] [Nonempty A] {n : ℕ} (Z : Fin n → A → ℝ)
    (h1 : ∀ i, (𝔼 a, Z i a) = 0) (h2 : ∀ i, (𝔼 a, Z i a ^ 2) = 1)
    (a : Finset (Fin n) → ℝ) (U : Finset (Finset (Fin n))) :
    (𝔼 v, (∑ S ∈ U, a S * mon Z S v)^2) = ∑ S ∈ U, a S^2 := by
  classical
  have expand v : (∑ S ∈ U,a S*mon Z S v)^2 =
      ∑ S ∈ U,∑ T ∈ U,(a S*a T)*(mon Z S v*mon Z T v) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro S _; rw [mul_sum]
    apply sum_congr rfl; intros; ring
  simp only [expand,expect_sum_comm, ← mul_expect,orth Z h1 h2]
  apply sum_congr rfl; intro S hS; simp [mul_ite,hS,sq]

private lemma lift_bound {I : Type*} [Fintype I] [Nonempty I] (W L : ℝ) (ψ : ℝ → ℝ) (lp : 0 ≤ L)
    (lip : ∀ s t, |ψ s - ψ t| ≤ L * |s - t|) (F G : I → ℝ) (sqerr : (𝔼 i, (F i - G i) ^ 2) = W) :
      |(𝔼 i,ψ (F i))-(𝔼 i,ψ (G i))| ≤ L*Real.sqrt W := by
    rw [← expect_sub_distrib]; apply (abs_expect_le ..).trans
    apply (expect_le_expect (s := univ) (fun i _ => lip (F i) (G i))).trans
    rw [← mul_expect]; apply mul_le_mul_of_nonneg_left _ lp
    apply Real.le_sqrt_of_sq_le; rw [← sqerr]
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |F i-G i|)

/-- **Discarded Fourier mass bounds the cost of lifting a Lipschitz test comparison.**
Let two product sources generate $n$ real coordinates from independent uniform seeds in
finite nonempty alphabets. Every coordinate has mean zero and second moment one under
each source. Evaluate the same real multilinear polynomial on both. For any retained
monomial family, call the sum of squared omitted coefficients $W$. On either source the
mean-square error of the truncated score equals $W$. For a test with Lipschitz constant
$L\ge0$, the discrepancy of its two full-score expectations is bounded by its discrepancy
on the truncated scores plus $2L\sqrt W$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition: Remark 11.64, p. 358, for the exact mean-square error of the omitted part,
and the proof of Corollary 11.69 with equation (11.32), pp. 362–363, for the bound with
coefficient $2L$. The book truncates by degree and compares Boolean with Gaussian inputs; here
the retained family is arbitrary and both inputs are finite uniform-seed product sources, and
the book's argument applies unchanged. -/
theorem spectral_tail_transfer {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {n : ℕ} (X : Fin n → A → ℝ) (Y : Fin n → B → ℝ) (a : Finset (Fin n) → ℝ)
    (K : Finset (Finset (Fin n))) (mX : ∀ i, (𝔼 u, X i u) = 0) (vX : ∀ i, (𝔼 u, X i u ^ 2) = 1)
    (mY : ∀ i, (𝔼 u, Y i u) = 0) (vY : ∀ i, (𝔼 u, Y i u ^ 2) = 1) (ψ : ℝ → ℝ) (L : ℝ)
    (lp : 0 ≤ L) (lip : ∀ s t, |ψ s - ψ t| ≤ L * |s - t|) :
    let sx := fun (U : Finset (Finset (Fin n))) (v : Fin n → A) => ∑ S ∈ U, a S * ∏ i ∈ S, X i (v i)
    let sy := fun (U : Finset (Finset (Fin n))) (v : Fin n → B) => ∑ S ∈ U, a S * ∏ i ∈ S, Y i (v i)
    let W := ∑ S ∈ Kᶜ, a S^2
    (𝔼 v, (sx univ v - sx K v)^2) = W ∧
      (𝔼 v, (sy univ v - sy K v)^2) = W ∧
      |(𝔼 v, ψ (sx univ v)) - (𝔼 v, ψ (sy univ v))| ≤
        |(𝔼 v, ψ (sx K v)) - (𝔼 v, ψ (sy K v))| + 2*L*Real.sqrt W := by
  classical
  intro sx sy W
  have ex : (𝔼 v,(sx univ v-sx K v)^2)=W := by
    have eq v : sx univ v-sx K v=∑ S ∈ Kᶜ,a S*mon X S v := by
      dsimp only [sx,sy,mon]; rw [← sum_add_sum_compl K]; ring
    simp_rw [eq]; exact tail_error X mX vX a _
  have ey : (𝔼 v,(sy univ v-sy K v)^2)=W := by
    have eq v : sy univ v-sy K v=∑ S ∈ Kᶜ,a S*mon Y S v := by
      dsimp only [sx,sy,mon]; rw [← sum_add_sum_compl K]; ring
    simp_rw [eq]; exact tail_error Y mY vY a _
  refine ⟨ex,ey,?_⟩
  have p := abs_le.mp (lift_bound W L ψ lp lip _ _ ex)
  have q := abs_le.mp (lift_bound W L ψ lp lip _ _ ey)
  rw [abs_le]; constructor <;> linarith [le_abs_self ((𝔼 v,ψ (sx K v))-(𝔼 v,ψ (sy K v))),
    neg_abs_le ((𝔼 v,ψ (sx K v))-(𝔼 v,ψ (sy K v)))]

end MathlibExt.Complexity
