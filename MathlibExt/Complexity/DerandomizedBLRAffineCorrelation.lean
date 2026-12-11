/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped NNReal symmDiff

private lemma pairChar {n : ℕ} (S T : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n T x = cubeChi n (S ∆ T) x := by
  let I := S ∩ T
  have hs : S \ I = S \ T := by ext; simp [I]
  have ht : T \ I = T \ S := by ext; simp [I]
  have left := prod_sdiff (f := fun i => cubeVal (x i)) (show I ⊆ S from inter_subset_left)
  have right := prod_sdiff (f := fun i => cubeVal (x i)) (show I ⊆ T from inter_subset_right)
  rw [hs] at left
  rw [ht] at right
  have dis : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  unfold cubeChi
  rw [Finset.symmDiff_def, prod_union dis, ← left, ← right]
  have sq := cubeChi_mul_self n I x
  unfold cubeChi at sq
  linear_combination (∏ i ∈ S \ T, cubeVal (x i)) * (∏ i ∈ T \ S, cubeVal (x i)) * sq

/-- **Affine soundness of small-bias BLR sampling.** Use a uniform first input, an independent
second input drawn from a nonnegative density of bias at most $\varepsilon$, and the usual
three-query parity check. If the acceptance probability is $(1+\theta)/2$, some affine parity
has correlation at least $\sqrt{\theta^2-\varepsilon}$ with the tested sign function. Equivalently
a Fourier coefficient has at least that magnitude; its sign selects the affine constant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 6.44, pp. 159–160, gives affine correlation at least
$\sqrt{\theta^2-\varepsilon}$ for the derandomized BLR test. With the total real square root
used here, a negative radicand gives the trivial zero lower bound, which is included in this
proof. -/
theorem derandomized_blr_affine_correlation {n : ℕ} (f φ : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hnn : ∀ x, 0 ≤ φ x) (hn : (𝔼 x, φ x) = 1)
    {ε θ : ℝ} (hε : 0 ≤ ε) (hb : ∀ S ≠ ∅, |boolFourierCoeff n φ S| ≤ ε)
    (accept : (𝔼 y, φ y * 𝔼 x, if f y * f x = f (cubeMul y x) then (1 : ℝ) else 0) =
      (1 + θ) / 2) : ∃ S, Real.sqrt (θ ^ 2 - ε) ≤ |boolFourierCoeff n f S| := by
  classical
  let a := boolFourierCoeff n f
  let c := boolConv f f
  have unit (x) : f x ^ 2 = 1 := by rcases hf x with h | h <;> simp [h]
  have norm : ∑ S, a S ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [unit,Fintype.expect_const]
  have test (y x) : (if f y * f x = f (cubeMul y x) then (1 : ℝ) else 0) =
      (1 + f y * (f x * f (cubeMul y x))) / 2 := by
    rcases hf y with h|h <;> rcases hf x with q|q <;>
      rcases hf (cubeMul y x) with r|r <;> norm_num [h,q,r]
  have μ : (𝔼 y, φ y * (f y * c y)) = θ := by
    simp_rw [test, ← expect_div, expect_add_distrib, Fintype.expect_const, ← mul_expect] at accept
    change (𝔼 y, φ y * ((1 + f y * c y) / 2)) = _ at accept
    simp only [← mul_div_assoc, mul_add, mul_one, ← expect_div,expect_add_distrib,hn] at accept
    linarith
  have variance : θ ^ 2 ≤ 𝔼 y, φ y * c y ^ 2 := by
    have nn := expect_nonneg (s := univ) (fun y _ =>
       mul_nonneg (hnn y) (sq_nonneg (f y * c y - θ)))
    have expand (y) : φ y * (f y * c y - θ)^2 =
        φ y * c y^2 - (φ y * (f y*c y)) * (2*θ) + φ y*θ^2 := by
      linear_combination φ y * c y ^ 2 * unit y
    simp only [expand,expect_add_distrib,expect_sub_distrib, ← expect_mul,μ,hn] at nn
    linarith
  have expansion (y) : c y = ∑ S, a S ^ 2 * cubeChi n S y := by
    simpa [c,a,boolFourierCoeff_boolConv,sq] using (sum_boolFourierCoeff_mul_cubeChi c y).symm
  let K (S T : Finset (Fin n)) := 𝔼 y, φ y * (cubeChi n S y * cubeChi n T y)
  have grams : (𝔼 y, φ y * c y ^ 2) = ∑ S, ∑ T, (a S ^ 2 * a T ^ 2) * K S T := by
    have expand (y) : φ y * c y ^ 2 = ∑ S, ∑ T, (a S ^ 2 * a T ^ 2) *
        (φ y * (cubeChi n S y * cubeChi n T y)) := by
      rw [expansion,sq,sum_mul]; simp_rw [mul_sum]
      apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _; ring
    simp_rw [expand,expect_sum_comm, ← mul_expect]; rfl
  obtain ⟨U,_,maxi⟩ :=
    (univ : Finset (Finset (Fin n))).exists_max_image (fun S => a S ^ 2) univ_nonempty
  have ker (S T) : K S T ≤ (if S = T then 1 else 0) + ε := by
    by_cases e : S = T
    · subst T; simpa [K,cubeChi_mul_self,hn] using hε
    · have ne : S ∆ T ≠ ∅ := by simpa using e
      have h := (le_abs_self _).trans (hb _ ne)
      simpa [K,pairChar,boolFourierCoeff_eq_expect,e] using h
  have row (S) : (∑ T, a S ^ 2 * a T ^ 2 * K S T) ≤ a S ^ 2 * (a U ^ 2 + ε) := by
    calc _ ≤ ∑ T, a S ^ 2 * a T ^ 2 * ((if S = T then 1 else 0) + ε) :=
           sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ker S T) (by positivity)
         _ = a S ^ 2 * (a S ^ 2 + ε) := by
           simp [mul_add,sum_add_distrib,mul_ite, ← mul_sum, ← sum_mul,norm]
         _ ≤ _ := mul_le_mul_of_nonneg_left
           (add_le_add_left (maxi S (mem_univ _)) ε) (sq_nonneg _)
  have le := (variance.trans_eq grams).trans (sum_le_sum (s := univ) (fun S _ => row S))
  rw [← sum_mul,norm,one_mul] at le
  exact ⟨U, (Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by rw [sq_abs]; linarith⟩)⟩

end BooleanCube
