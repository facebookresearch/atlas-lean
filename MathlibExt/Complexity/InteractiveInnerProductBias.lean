/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open BooleanCube Protocol

/-- **Interactive prediction bias for uniform binary inner product.**
Alice receives a uniform subset $S$ of $n$ positions and independently Bob receives a
uniform sign word $y$. The target sign is the product of $y_i$ for $i\in S$. Any deterministic
binary communication tree of depth $d$ achieves prediction bias $b$ satisfying
$2^n b^2\le 2^d$. Here $b$ is the mean product of prediction and target, equivalently twice
the success probability minus one; a true output predicts the positive sign. Arbitrarily
many changes of speaker are allowed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, Lemma 5.5 and Theorem 5.6, pp. 66–67.
This is a leaf-density refinement of the rectangle discrepancy estimate. -/
theorem interactive_inner_product_bias {n : ℕ} (p : Protocol (Finset (Fin n)) (BoolCube n)) :
    let b := 𝔼 S, 𝔼 y, cubeVal (p.eval S y)*cubeChi n S y
    (2:ℝ)^n*b^2 ≤ 2^p.depth := by
  classical
  intro b
  let L := p.leaves
  let A (l : L) (S : Finset (Fin n)) : ℝ := if ∃ y, p.transcript S y=l.val then 1 else 0
  let B (l : L) (y : BoolCube n) : ℝ := if ∃ S, p.transcript S y=l.val then 1 else 0
  let pred (l : L) := decide (∃ S y, p.transcript S y=l.val ∧ p.eval S y=true)
  have rect l S y : A l S*B l y = if p.transcript S y=l.val then 1 else 0 := by
    have iff := p.transcript_eq_iff l.val S y
    dsimp [A,B]; split_ifs <;> simp_all
  have bit S y : pred ⟨p.transcript S y,p.transcript_mem_leaves S y⟩ = p.eval S y := by
    apply Bool.eq_iff_iff.mpr; dsimp only [pred]; rw [decide_eq_true_eq]; constructor
    · rintro ⟨T,z,e,h⟩; exact (p.eval_eq_of_transcript_eq e).symm.trans h
    · exact fun h => ⟨S,y,rfl,h⟩
  have unique (v : L → ℝ) S y : (∑ l, A l S*B l y*v l) =
      v ⟨p.transcript S y,p.transcript_mem_leaves S y⟩ := by
    simp_rw [rect]; rw [sum_eq_single ⟨p.transcript S y,p.transcript_mem_leaves S y⟩]
    · simp
    · intro l _ ne; simp [show p.transcript S y ≠ l.val from fun h => ne (Subtype.ext h.symm)]
    · simp
  let prob l := (𝔼 S, A l S)*(𝔼 y, B l y)
  let corr l := 𝔼 S, A l S*boolFourierCoeff n (B l) S
  have sumP : ∑ l, prob l = 1 := by
    simp only [prob,expect_mul,mul_expect, ← expect_sum_comm]
    rw [expect_comm]
    have u S y := unique (fun _ => 1) S y; simpa using congrArg
      (fun v : Finset (Fin n) → BoolCube n → ℝ => 𝔼 S, 𝔼 y, v S y) (funext fun S => funext (u S))
  have sumB : ∑ l, corr l*cubeVal (pred l) = b := by
    simp only [corr,boolFourierCoeff_eq_expect,mul_expect,expect_mul, ← expect_sum_comm]
    apply expect_congr rfl; intro S _; apply expect_congr rfl; intro y _
    rw [← bit, ← unique (fun l => cubeVal (pred l)) S y,sum_mul]; apply sum_congr rfl; intros; ring
  have localBound l : (corr l)^2*(2:ℝ)^n ≤ prob l := by
    have cs := expect_mul_sq_le_sq_mul_sq univ (A l) (boolFourierCoeff n (B l))
    have aa S : A l S^2 = A l S := by dsimp [A]; split <;> norm_num
    have bb y : B l y^2 = B l y := by dsimp [B]; split <;> norm_num
    simp only [aa] at cs
    have e : (𝔼 S, boolFourierCoeff n (B l) S^2) = (𝔼 y, B l y)/(2:ℝ)^n := by
      rw [Fintype.expect_eq_sum_div_card, ← expect_sq_eq_sum_boolFourierCoeff_sq]; simp [bb]
    rw [e] at cs; dsimp only [prob]; change corr l^2 ≤ _ at cs
    apply (le_div_iff₀ (by positivity)).mp; simpa only [mul_div_assoc] using cs
  have cs := sum_mul_sq_le_sq_mul_sq univ corr (fun l => cubeVal (pred l))
  rw [sumB] at cs; simp only [sq (cubeVal _),cubeVal_mul_self,sum_const,card_univ,nsmul_eq_mul,
    mul_one] at cs
  have mass := sum_le_sum (s := univ) fun l _ => localBound l
  rw [← sum_mul,sumP] at mass
  have width : (Fintype.card L:ℝ) ≤ 2^p.depth := by
    rw [Fintype.card_coe]; exact_mod_cast p.card_leaves_le
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left cs (show 0 ≤ (2:ℝ)^n by positivity),
    mul_le_mul_of_nonneg_left mass (show 0 ≤ (Fintype.card L:ℝ) by positivity)]) width

end MathlibExt.Computability.CommunicationComplexity
