/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real StatMech.Probability
open scoped BigOperators

/-- **Low-degree Walsh truncation is bounded below exponent two.**
For $1<p\le2$, apply a real multiplier of modulus at most one through degree $k$ and zero
at larger degrees. Both the output $p$-norm and its second norm are at most
$(1/\sqrt{p-1})^k$ times the original $p$-norm. The hard cutoff is included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.8(b), p. 271, asks for the degree-cutoff projection bound
when the norm exponent lies between one and two. The bound is proved here also for signed
spectral multipliers of magnitude at most one within the cutoff, using the lower-exponent input
norm on the right. -/
theorem lower_exponent_degree_projection {n : ℕ} (f : BoolCube n → ℝ) (k : ℕ) (p : ℝ)
    (hp : 1 < p) (p2 : p ≤ 2) :
    let P := fun (w : Finset (Fin n) → ℝ) (x : BoolCube n) =>
      ∑ S : Finset (Fin n) with S.card≤k,w S*boolFourierCoeff n f S*cubeChi n S x
    (∀ w : Finset (Fin n) → ℝ,(∀ S,S.card≤k → |w S|≤1) →
      bnt_qnorm p (P w) ≤ bnt_qnorm 2 (P w) ∧ bnt_qnorm 2 (P w) ≤ (1/sqrt (p-1))^k*bnt_qnorm p f) ∧
      bnt_qnorm p (P (fun _ => 1)) ≤ (1/sqrt (p-1))^k*bnt_qnorm p f := by
  classical
  intro P
  have pp : 0<p := by linarith
  have mono (g : BoolCube n → ℝ) : bnt_qnorm p g ≤ bnt_qnorm 2 g := by
    let N := (2:ℝ)^n
    have np : 0<N := by dsimp [N]; positivity
    have avg (u : BoolCube n → ℝ) : (∑ x,N⁻¹*u x)=𝔼 x,u x := by
      rw [←mul_sum,expect_eq_sum_div_two_pow]; dsimp [N]; ring
    have unit : (∑ _ : BoolCube n,N⁻¹)=1 := by simp [N]
    have conc := (concaveOn_rpow (show 0 ≤ p/2 by linarith) (show p/2 ≤ 1 by linarith)).le_map_sum
      (fun (_ : BoolCube n) _ => inv_nonneg.mpr np.le) unit (p := fun x => |g x|^2)
      (fun x _ => sq_nonneg _)
    simp only [smul_eq_mul,avg] at conc
    have pow x : (|g x|^2)^(p/2)=|g x|^p := by
      rw [←rpow_two,←rpow_mul (abs_nonneg _)]; congr 1; ring
    simp_rw [pow,sq_abs] at conc
    have root := rpow_le_rpow (expect_nonneg (fun x _ => rpow_nonneg (abs_nonneg (g x)) p)) conc
      (by positivity : 0 ≤ 1/p)
    dsimp [bnt_qnorm,bnt_qnormPow]; simp_rw [bnt_uexp_eq_expect,rpow_two,sq_abs]
    rw [←rpow_mul (expect_nonneg fun x _ => sq_nonneg (g x))] at root
    convert root using 2; field_simp
  let r := p-1; have rp : 0<r := sub_pos.mpr hp; have r1 : r≤1 := by dsimp [r]; linarith
  have bound w (hw : ∀ S : Finset (Fin n),S.card≤k → |w S|≤1) :
      bnt_qnorm 2 (P w) ≤ (1/sqrt r)^k*bnt_qnorm p f := by
    have cf S : boolFourierCoeff n (P w) S=if S.card≤k then w S*boolFourierCoeff n f S else 0 := by
      have repr x : P w x=
          ∑ T,(if T.card≤k then w T*boolFourierCoeff n f T else 0)*cubeChi n T x := by
        dsimp only [P]; rw [sum_filter]; apply sum_congr rfl; intro T _; split_ifs <;> ring
      rw [funext repr,boolFourierCoeff_sum_mul_cubeChi]
    have l : r^k*(𝔼 x,P w x^2) ≤ boolNoiseStab r f := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq,mul_sum,boolNoiseStab_eq_sum]
      apply sum_le_sum; intro S _
      rw [cf]; split_ifs with le
      · rw [mul_pow,←mul_assoc]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have b := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hw S le); rw [sq_abs,one_pow] at b
        exact (mul_le_of_le_one_right (pow_nonneg rp.le _) b).trans
          (pow_le_pow_of_le_one rp.le r1 le)
      · rw [zero_pow (by decide : 2≠0),mul_zero]; positivity
    have e := l.trans (boolNoiseStab_le_bnt_qnorm_sq rp.le r1 f)
    rw [show 1+r=p by dsimp [r]; ring,←bnt_qnorm_two_sq] at e
    have s : 0<sqrt r := sqrt_pos.mpr rp
    rw [one_div,inv_pow,←div_eq_inv_mul]; apply (le_div_iff₀ (pow_pos s _)).mpr
    apply (sq_le_sq₀ (mul_nonneg (bnt_qnorm_nonneg ..) (pow_nonneg s.le _))
      (bnt_qnorm_nonneg ..)).mp
    rw [mul_pow,pow_right_comm (sqrt r),sq_sqrt rp.le,mul_comm]; exact e
  exact ⟨fun w hw => ⟨mono _,bound w hw⟩,(mono _).trans (bound _ (fun _ _ => by norm_num))⟩

end BooleanCube
