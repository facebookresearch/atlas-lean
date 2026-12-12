/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open StatMech.Probability Finset Real
open scoped BigOperators

private lemma bit (r a b c d : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1 / 2) :
    ((a+b)/2)^2*((c+d)/2)^2 ≤
      (1+r)/4*(a^2*c^2)+(1-r)/4*(a^2*d^2)+(1-r)/4*(b^2*c^2)+(1+r)/4*(b^2*d^2) := by
  let A := (a+b)/2; let B := (a-b)/2; let C := (c+d)/2; let D := (c-d)/2
  have p := mul_nonneg (show 0≤1-2*r by linarith) (add_nonneg (sq_nonneg (A*D)) (sq_nonneg (B*C)))
  have s := mul_nonneg (show 0≤2*r by linarith) (sq_nonneg (A*D+B*C))
  have t := sq_nonneg (B*D); dsimp only [A,B,C,D] at p s t; linarith only [p,s,t]

private lemma asMean {n : ℕ} (f : BoolCube n → ℝ) : bnt_uexp f=𝔼 x,f x := by
  rw [bnt_uexp,Fintype.expect_eq_sum_div_card,card_boolCube,Fintype.card_fin]; push_cast; rfl
private lemma halve {n : ℕ} (f : BoolCube (n + 1) → ℝ) :
    (𝔼 x,f x)=((𝔼 x,f (Fin.cons false x))+(𝔼 x,f (Fin.cons true x)))/2 := by
  rw [← asMean,bnt_uexp_cons_split,Fintype.sum_bool,asMean,asMean,add_comm]

private lemma squareBound {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1 / 2) (n : ℕ)
    (f g : BoolCube n → ℝ) : (𝔼 x,f x)^2*(𝔼 x,g x)^2 ≤
      𝔼 x,f x^2*bnt_noiseOp r (fun y => g y^2) x := by
  induction n with
  | zero => rw [bnt_noiseOp_fin_zero]; simp
  | succ n ih =>
    let F (b : Bool) (x : BoolCube n) := f (Fin.cons b x)
    let G (b : Bool) (x : BoolCube n) := g (Fin.cons b x)
    let A b := 𝔼 x,F b x; let B b := 𝔼 x,G b x
    let C i j := 𝔼 x,F i x^2*bnt_noiseOp r (fun y => G j y^2) x
    let u := (1+r)/4; let v := (1-r)/4
    have U : 0≤u := by dsimp [u]; linarith
    have V : 0≤v := by dsimp [v]; linarith
    have bound i j : A i^2*B j^2≤C i j := ih (F i) (G j)
    rw [halve f,halve g,halve (fun x => f x^2*_)]
    apply (bit r (A false) (A true) (B false) (B true) h₀ h₁).trans
    have sum := add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (bound false false) U)
      (mul_le_mul_of_nonneg_left (bound false true) V))
      (mul_le_mul_of_nonneg_left (bound true false) V))
      (mul_le_mul_of_nonneg_left (bound true true) U)
    apply sum.trans_eq
    simp_rw [bnt_noiseOp_cons_false,bnt_noiseOp_cons_true,mul_add,
      mul_left_comm (_^2) ((1+r)/2),mul_left_comm (_^2) ((1-r)/2),
      expect_add_distrib, ← mul_expect]; dsimp only [u,v,C,F,G]; ring

/-- **Two noisy squared responses cannot both avoid their means.**
Evaluate real scores $f,g$ on two uniform sign words of length $n$ with independent
coordinate pairs of correlation $r$, where $0\le r\le1/2$. The mean of $f(x)^2g(y)^2$
is at least $(\mathbb E|f|)^2(\mathbb E|g|)^2$. The noise operator averages the second
squared response conditionally on the first input. Scores of either sign are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Reverse Two-Function Hypercontractivity Theorem as posed in Exercise
10.6, pp. 314–315, and Exercise 10.8, p. 315, which asks for the one-bit half-exponent proof.
The half-exponent inequality in every finite dimension with its direct squared-score formulation
is proved here. -/
theorem paired_square_noise_lower_bound {n : ℕ} (f g : BoolCube n → ℝ)
    (r : Set.Icc (0 : ℝ) (1 / 2)) :
    (𝔼 x, |f x|)^2 * (𝔼 y, |g y|)^2 ≤ 𝔼 x, f x^2 * boolNoiseOp r (fun y => g y^2) x := by
  simpa only [sq_abs,bnt_noiseOp_eq_boolNoiseOp] using
    squareBound r.property.1 r.property.2 n (fun x => |f x|) (fun x => |g x|)

end BooleanCube
