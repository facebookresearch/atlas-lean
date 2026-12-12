/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Deleting one Walsh frequency leaves an exact optimal sign margin.**
Fix a sign-valued target $f$ and a frequency $S$. Among real scores bounded in magnitude by
one and having zero coefficient at $S$, the largest possible uniform signed margin against
$f$ is $(1-|c|)/(1+|c|)$, where $c$ is the target coefficient at $S$. Subtracting the
forbidden parity component and dividing by $1+|c|$ attains this value.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.10(a,b), p. 135, asks which sign tables can be represented by
a polynomial threshold omitting the full-degree parity. The optimal normalized pointwise margin
when an arbitrary one frequency is forbidden, and a table attaining it under a uniform unit
bound, are proved here; the exercise does not state this margin. -/
theorem missing_frequency_sign_margin {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n))
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    let c := boolFourierCoeff n f S
    let a := (1-|c|)/(1+|c|)
    let fit := fun g : BoolCube n → ℝ => boolFourierCoeff n g S=0 ∧ ∀ x,|g x|≤1
    let g := fun x => (1/(1+|c|))*(f x-c*cubeChi n S x)
    fit g ∧ (∀ x,a ≤ f x*g x) ∧ IsGreatest {b : ℝ | ∃ h,fit h ∧ ∀ x,b ≤ f x*h x} a := by
  classical
  intro c a fit g
  have den : 0<1+|c| := by positivity
  have absF x : |f x|=1 := by rcases hf x with h|h <;> simp [h]
  have absC x : |cubeChi n S x|=1 := by rcases cubeChi_eq_one_or_neg_one S x with h|h <;> simp [h]
  have fg : fit g := by
    refine ⟨?_,?_⟩
    · dsimp only [g]; rw [boolFourierCoeff_const_mul,boolFourierCoeff_sub,
        boolFourierCoeff_const_mul,boolFourierCoeff_cubeChi]; simp [c]
    · intro x; dsimp only [g]
      rw [abs_mul,abs_of_pos (one_div_pos.mpr den),one_div,←div_eq_inv_mul,div_le_one den]
      rw [sub_eq_add_neg]; apply (abs_add_le ..).trans_eq; rw [absF,abs_neg,abs_mul,absC,mul_one]
  have margin x : a ≤ f x*g x := by
    have b := le_abs_self (c*(f x*cubeChi n S x))
    rw [abs_mul,abs_mul,absF,absC,mul_one,mul_one] at b
    have sq : f x*f x=1 := by rcases hf x with e|e <;> simp [e]
    dsimp only [a,g]; apply (div_le_iff₀ den).mpr; field_simp [den.ne']; nlinarith only [sq,b]
  refine ⟨fg,margin,⟨⟨g,fg,margin⟩,?_⟩⟩
  rintro b ⟨h,good,lo⟩; let s := if 0 ≤ c then (1:ℝ) else -1
  let z := fun x => s*(f x*cubeChi n S x)
  let v := fun x => f x*h x
  have avz : (𝔼 x,z x)=|c| := by
    dsimp only [z]; rw [←mul_expect,←boolFourierCoeff_eq_expect]; change s*c=|c|
    by_cases l : 0≤c
    · simp [s,l,abs_of_nonneg l]
    · simp [s,l,abs_of_neg (lt_of_not_ge l)]
  have zero : (𝔼 x,v x*z x)=0 := by
    have e x : v x*z x=s*(h x*cubeChi n S x) := by
      dsimp [v,z]; rcases hf x with u|u <;> rw [u] <;> ring
    simp_rw [e,←mul_expect,←boolFourierCoeff_eq_expect,good.1,mul_zero]
  have unit x : |z x|=1 := by
    dsimp [z]; rw [abs_mul,abs_mul,absF,absC]; dsimp [s]; split_ifs <;> norm_num
  have upper x : v x ≤ 1 := (le_abs_self _).trans (by
    dsimp [v]; rw [abs_mul,absF,one_mul]; exact good.2 x)
  have l := expect_le_expect (s := univ) (fun x _ => mul_le_mul_of_nonneg_right (lo x)
    (by linarith only [(abs_le.mp (unit x).le).1] : 0 ≤ 1+z x))
  have u := expect_le_expect (s := univ) (fun x _ => mul_le_mul_of_nonneg_right (upper x)
    (sub_nonneg.mpr (abs_le.mp (unit x).le).2))
  change (𝔼 x,b*(1+z x)) ≤ 𝔼 x,v x*(1+z x) at l
  simp_rw [mul_add,mul_one,expect_add_distrib,Fintype.expect_const,
    ←mul_expect,avz,zero,add_zero] at l
  simp_rw [mul_sub,mul_one,one_mul,expect_sub_distrib,zero,sub_zero,Fintype.expect_const,avz] at u
  apply (le_div_iff₀ den).mpr; linarith only [l,u]

end BooleanCube
