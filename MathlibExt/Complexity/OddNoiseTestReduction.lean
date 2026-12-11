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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma antipode_coeff {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun x => f (fun i => !x i)) S = (-1:ℝ)^S.card*boolFourierCoeff n f S := by
  let a : BoolCube n := fun _ => false
  have tr := expect_comp_cubeMul (fun x => f (fun i => !x i)*cubeChi n S x) a
  have back x : (fun i => !(cubeMul x a i)) = x := by funext i; cases b : x i <;> simp [cubeMul,a,b]
  have ch : cubeChi n S a = (-1:ℝ)^S.card := by simp [cubeChi,a]
  simp only [back,cubeChi_cubeMul,ch, ← mul_assoc, ← expect_mul] at tr
  rw [boolFourierCoeff_eq_expect,boolFourierCoeff_eq_expect,mul_comm]; exact tr.symm

/-- **Negative-correlation noise tests reduce to the odd part.**
Let $f$ assign real values in $[-1,1]$ to the uniform $n$-bit sign cube and let $0\le r\le1$.
Write $o(x)=(f(x)-f(-x))/2$ and $e(x)=(f(x)+f(-x))/2$. The negative-correlation test score
$(1-\operatorname{Stab}_{-r}(f))/2$ equals $(1+\operatorname{Stab}_r(o))/2$ minus
$\operatorname{Stab}_r(e)/2$, a nonnegative correction. The odd part is bounded by one,
has zero mean, and at every coordinate its stable influence (the sum of squared coefficients
containing the coordinate, weighted by $r^{\max\{|S|-1,0\}}$) is no larger than that of $f$.
For sign-valued $f$ the score is the probability of unequal outputs at correlation $-r$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Equations (11.37)–(11.38), pp. 366–367, compare the negative-correlation
score to positive stability of the odd part for interior correlations. The identity retaining
the even-part correction, including both endpoints in the stated parametrization, is proved
here. -/
theorem odd_noise_test_reduction {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    let o := fun x => (f x-f (fun i => !x i))/2
    let e := fun x => (f x+f (fun i => !x i))/2
    let inf := fun (g : BoolCube n → ℝ) (i : Fin n) =>
      ∑ S : Finset (Fin n) with i ∈ S, r^(S.card-1)*boolFourierCoeff n g S^2
    (1-boolNoiseStab (-r) f)/2 = (1+boolNoiseStab r o)/2-boolNoiseStab r e/2 ∧
      0 ≤ boolNoiseStab r e ∧ (∀ x, |o x| ≤ 1) ∧ (𝔼 x, o x)=0 ∧ ∀ i, inf o i ≤ inf f i := by
  intro o e inf
  have coeff S : boolFourierCoeff n o S = (if Odd S.card then boolFourierCoeff n f S else 0) ∧
      boolFourierCoeff n e S = (if Even S.card then boolFourierCoeff n f S else 0) := by
    dsimp only [o,e]; simp only [div_eq_inv_mul,boolFourierCoeff_const_mul,boolFourierCoeff_sub,
      boolFourierCoeff_add,antipode_coeff]
    rcases Nat.even_or_odd S.card with h|h
    · simp [h,Nat.not_odd_iff_even.mpr h,h.neg_one_pow]; ring
    · simp [h,Nat.not_even_iff_odd.mpr h,h.neg_one_pow]; ring
  have split : boolNoiseStab (-r) f = boolNoiseStab r e-boolNoiseStab r o := by
    simp only [boolNoiseStab_eq_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro S _
    rw [(coeff S).1,(coeff S).2]; rcases Nat.even_or_odd S.card with h|h
    · simp [h,Nat.not_odd_iff_even.mpr h,h.neg_pow]
    · simp [h,Nat.not_even_iff_odd.mpr h,h.neg_pow]
  refine ⟨by linarith,?_,?_,?_,?_⟩
  · rw [boolNoiseStab_eq_sum]
    exact sum_nonneg fun S _ => mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)
  · intro x; dsimp [o]; rw [abs_div]; norm_num
    linarith [abs_sub (f x) (f (fun i => !x i)),hf x,hf (fun i => !x i)]
  · rw [expect_eq_boolFourierCoeff_empty,(coeff ∅).1]; simp
  · intro i; apply sum_le_sum; intro S _; rw [(coeff S).1]; split
    · rfl
    · simp [mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _)]

end BooleanCube
