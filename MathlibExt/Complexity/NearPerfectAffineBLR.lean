/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Bool
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

/-- **Near-perfect small-bias BLR acceptance forces a closer affine parity.**
Let $f$ be sign-valued on the uniform $n$-bit cube. Take an independent offset from a
nonempty finite uniform seed. Suppose distinct parity signs on this offset have pairwise
correlations of magnitude at most $0\le e<1$ (equivalently, all nonempty parities have
bias at most $e$). The test accepts when $f(x)f(y)=f(xy)$, where word multiplication is
coordinatewise on signs. If its acceptance is $(1+t)/2$ with $t\ge0$ and
$2t^2\ge1+e$, some parity has squared uniform correlation at least $(t-e)/(1-e)$ with
$f$; equivalently, some Fourier coefficient satisfies $|\hat f(S)|\ge\sqrt{(t-e)/(1-e)}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 6.44, pp. 159–160, gives an affine-correlation guarantee for
derandomized BLR. Exercises 6.32–6.33, p. 168, ask for sharpenings including near-perfect
acceptance. The source's test draws the offset from an arbitrary $\varepsilon$-biased density;
only offsets uniform on a finite seed are treated here. Exercise 6.33 asks to show this bound
for acceptance probability $1-\delta$ near $1$: some $\gamma^*$ has
$|\hat f(\gamma^*)|\ge\sqrt{1-2\delta-\varepsilon}/\sqrt{1-\varepsilon}$, which is the conclusion
here with $t=1-2\delta$. The exercise gives no explicit threshold; this theorem assumes
$2t^2\ge1+e$. -/
theorem near_perfect_affine_blr {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) (y : R → BoolCube n)
    (e t : ℝ) (ep : 0 ≤ e) (small : e < 1)
    (high : Real.sqrt ((1 + e) / 2) ≤ t)
    (bias : ∀ S T : Finset (Fin n), S≠T → |𝔼 r,cubeChi n S (y r)*cubeChi n T (y r)|≤e)
    (pass : (𝔼 r,𝔼 x,if f x*f (y r)=f (cubeMul (y r) x) then (1:ℝ) else 0)=(1+t)/2) :
    ∃ S : Finset (Fin n),(t-e)/(1-e) ≤ boolFourierCoeff n f S^2 := by
  classical
  have ht : 1+e≤2*t^2 := by
    have pos : 0≤(1+e)/2 := by linarith
    have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) high 2
    rw [Real.sq_sqrt pos] at H; linarith
  let w S := boolFourierCoeff n f S^2; let H := boolConv f f
  let K S T := 𝔼 r,cubeChi n S (y r)*cubeChi n T (y r)
  have w0 S : 0≤w S := sq_nonneg _
  have w1 : ∑ S,w S=1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have sq x : f x^2=1 := by rcases sg x with a|a <;> simp [a]
    simp [sq]
  have inv x : H x=∑ S,w S*cubeChi n S x := by
    simpa [H,w,sq,boolFourierCoeff_boolConv] using (sum_boolFourierCoeff_mul_cubeChi H x).symm
  have p r x : (if f x*f (y r)=f (cubeMul (y r) x) then (1:ℝ) else 0)=
      (1+f (y r)*(f x*f (cubeMul (y r) x)))/2 := by
    rcases sg x with a|a <;> rcases sg (y r) with b|b <;>
      rcases sg (cubeMul (y r) x) with c|c <;> norm_num [a,b,c]
  have mean : (𝔼 r,f (y r)*H (y r))=t := by
    simp_rw [p, ← expect_div,expect_add_distrib,Fintype.expect_const, ← mul_expect] at pass
    change (1+(𝔼 r,f (y r)*H (y r)))/2=(1+t)/2 at pass; linarith
  have row S : (𝔼 r,cubeChi n S (y r)*H (y r)) ≤ e+(1-e)*w S := by
    have atX r : cubeChi n S (y r)*H (y r)=∑ T,w T*(cubeChi n S (y r)*cubeChi n T (y r)) := by
      rw [inv,mul_sum]; apply sum_congr rfl; intros; ring
    simp_rw [atX,expect_sum_comm, ← mul_expect]
    have kk T : K S T ≤ e+(if S=T then 1-e else 0) := by
      by_cases same : S=T
      · subst T; simp [K,cubeChi_mul_self]
      · simpa [same,K] using (le_abs_self _).trans (bias _ _ same)
    calc _ ≤ ∑ T,w T*(e+(if S=T then 1-e else 0)) := sum_le_sum fun T _ =>
               mul_le_mul_of_nonneg_left (kk T) (w0 T)
         _ = _ := by simp [mul_add,sum_add_distrib, ← sum_mul,mul_ite,w1]; ring
  obtain ⟨U,_,maxi⟩ := univ.exists_max_image w univ_nonempty
  have sqBound : t^2 ≤ e+(1-e)*w U := by
    have cs := expect_mul_sq_le_sq_mul_sq univ (fun r => f (y r)) (fun r => H (y r))
    have ss r : f (y r)^2=1 := by rcases sg (y r) with a|a <;> simp [a]
    rw [mean] at cs; simp_rw [ss,Fintype.expect_const,one_mul] at cs
    have exp r : H (y r)^2 = ∑ S,w S*(cubeChi n S (y r)*H (y r)) := by
      rw [sq]
      conv_lhs => lhs; rw [inv]
      rw [sum_mul]; apply sum_congr rfl; intros; ring
    simp_rw [exp,expect_sum_comm, ← mul_expect] at cs
    have le S : (𝔼 r,cubeChi n S (y r)*H (y r)) ≤ e+(1-e)*w U := by
      have gt := mul_le_mul_of_nonneg_left (maxi S (mem_univ _)) (show 0≤1-e by linarith)
      linarith [row S]
    exact cs.trans ((sum_le_sum (s := univ) fun S _ =>
      mul_le_mul_of_nonneg_left (le S) (w0 S)).trans_eq (by
      rw [← sum_mul,w1,one_mul]))
  have heavy : 1≤2*w U := by
    by_contra! bad; nlinarith only [sqBound,ht,mul_pos (sub_pos.mpr small) (sub_pos.mpr bad)]
  have sign r : 0≤cubeChi n U (y r)*H (y r) := by
    have other : (∑ S ∈ univ.erase U,w S)=1-w U := by
      linarith only [sum_erase_add univ w (mem_univ U),w1]
    have h S : -w S ≤ w S*(cubeChi n U (y r)*cubeChi n S (y r)) := by
      rcases cubeChi_eq_one_or_neg_one U (y r) with a|a <;>
        rcases cubeChi_eq_one_or_neg_one S (y r) with b|b <;> simp [a,b,w0]
    have H0 := sum_le_sum (s := univ.erase U) (fun S _ => h S)
    rw [sum_neg_distrib,other] at H0
    rw [inv,mul_sum]
    simp_rw [show ∀ S,cubeChi n U (y r)*(w S*cubeChi n S (y r))=
      w S*(cubeChi n U (y r)*cubeChi n S (y r)) by intro; ring]
    rw [← sum_erase_add _ _ (mem_univ U),cubeChi_mul_self,mul_one]; linarith
  have sharp : t≤e+(1-e)*w U := by
    rw [← mean]; apply le_trans _ (row U); apply expect_le_expect; intro r _
    rcases sg (y r) with a|a <;> rcases cubeChi_eq_one_or_neg_one U (y r) with b|b <;>
      have h := sign r <;> simp_all
  exact ⟨U,(div_le_iff₀ (sub_pos.mpr small)).mpr (by dsimp only [w] at sharp; linarith)⟩

end BooleanCube
