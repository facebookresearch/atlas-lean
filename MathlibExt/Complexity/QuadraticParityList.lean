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

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma sqmean {n : ℕ} (f : BoolCube n → ℝ) (S : Finset (Fin n)) :
    boolFourierCoeff n f S ^ 2 = 𝔼 y, boolConv f f y * cubeChi n S y := by
  rw [sq, ← boolFourierCoeff_boolConv,boolFourierCoeff_eq_expect]

/-- **Exact parity list size for a binary quadratic phase.**
Let $f$ be a sign table on $n$ bits such that for every shift $y$ the function
$x\mapsto f(x)f(xy)$ is a signed parity, where multiplication of words means multiplying
their signs coordinatewise. This is the translation-derivative condition of a quadratic
phase. Let $R$ be the directions where that derivative is constant over all $x$. Each
nonzero uniform parity correlation has square $|R|/2^n$. In particular the number of
parities having nonzero correlation with $f$, times $|R|$, is exactly $2^n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Propositions 6.27–6.28, p. 152, concern preservation of bentness;
Proposition 6.50, p. 162, gives the degree drop under translation differences. Exercise 6.19,
p. 165, asks for a bentness characterization from quadratic normal form. The exact parity list
size under the translation-derivative hypothesis is proved here. -/
theorem quadratic_parity_list {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (quadratic : ∀ y, ∃ (b : Bool) (T : Finset (Fin n)), ∀ x,
      f x * f (cubeMul x y) = cubeVal b * cubeChi n T x) :
    let R := univ.filter fun y => ∀ u v, f u*f (cubeMul u y) = f v*f (cubeMul v y)
    let L := univ.filter fun S => boolFourierCoeff n f S ≠ 0
    (∀ S ∈ L, boolFourierCoeff n f S^2 = R.card/(2:ℝ)^n) ∧ L.card*R.card = 2^n := by
  classical
  intro R L
  have ac y : boolConv f f y = 𝔼 x, f x * f (cubeMul x y) := by simp [boolConv,cubeMul_comm y]
  have zero y (out : y ∉ R) : boolConv f f y = 0 := by
    obtain ⟨b,T,form⟩ := quadratic y
    have ne : T ≠ ∅ := by rintro rfl; apply out; simp [R,form]
    rw [ac]; simp_rw [form, ← mul_expect]; rw [Fintype.expect_eq_sum_div_card,sum_cubeChi_eq_ite]
    simp [ne]
  have flat (S) (keep : S ∈ L) : boolFourierCoeff n f S^2 = R.card/(2:ℝ)^n := by
    have non := (mem_filter.mp keep).2
    have point (y) : boolConv f f y*cubeChi n S y = if y ∈ R then 1 else 0 := by
      by_cases h : y ∈ R
      · let o : BoolCube n := fun _ => true
        let b := f o*f (cubeMul o y)
        have der x : f x*f (cubeMul x y) = b := (mem_filter.mp h).2 x o
        have trans x : f (cubeMul x y) = b*f x := by
          rw [← der x]; rcases sg x with a|a <;> simp [a]
        have same := expect_comp_cubeMul (fun x => f x*cubeChi n S x) y
        have ident x : f (cubeMul x y)*cubeChi n S (cubeMul x y) =
            (b*cubeChi n S y)*(f x*cubeChi n S x) := by rw [trans,cubeChi_cubeMul]; ring
        simp only [ident, ← mul_expect, ← boolFourierCoeff_eq_expect] at same
        rw [ac,ite_eq_left h]; simp_rw [der,Fintype.expect_const]
        exact mul_right_cancel₀ non (same.trans (one_mul _).symm)
      · simp [h,zero y h]
    rw [sqmean]; simp_rw [point]; simp [Fintype.expect_eq_sum_div_card,BoolCube]
  refine ⟨flat,?_⟩
  have parse := expect_sq_eq_sum_boolFourierCoeff_sq f
  have norm x : f x^2=1 := by rcases sg x with a|a <;> norm_num [a]
  simp only [norm,Fintype.expect_const] at parse
  have outside i (_ : i ∈ univ) (h : i ∉ L) : boolFourierCoeff n f i^2 = 0 := by
    have z : boolFourierCoeff n f i=0 := by simpa [L] using h
    simp [z]
  rw [← sum_subset (filter_subset ..) outside,sum_congr rfl flat,sum_const,nsmul_eq_mul] at parse
  have sz : (L.card:ℝ)*R.card=2^n := by field_simp at parse; linarith
  exact_mod_cast sz

end BooleanCube
