/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real

/-- **The smallest atom bounds the higher moments of a discrete input.**
Let a real random variable have finite nonempty support, with positive probability mass
at each support value and total mass one. Write $\lambda$ for the smallest of those masses.
For every real $q>2$ its probability-weighted $q$-norm is at most
$(1/\lambda)^{1/2-1/q}$ times its quadratic norm. The quadratic norm may be zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 10.17, first norm inequality, p. 291. -/
theorem least_atom_moment_bound (S : Finset ℝ) (hS : S.Nonempty) (law :
    {p : ℝ → ℝ // (∀ x ∈ S, 0 < p x) ∧ (∑ x ∈ S, p x) = 1}) (q : ℝ) (hq : 2 < q) :
    let p := law.val
    let l := S.inf' hS p
    let m := ∑ x ∈ S,p x*x^2
    (∑ x ∈ S,p x*|x|^q)^(1/q) ≤ (1/l)^(1/2-1/q)*sqrt m := by
  classical
  intro p l m
  have hp := law.property.1
  have lp : 0<l := (lt_inf'_iff ..).mpr hp
  have mn : 0≤m := sum_nonneg fun x hx => mul_nonneg (hp x hx).le (sq_nonneg _)
  have cap x (hx : x∈S) : x^2 ≤ m/l := by
    apply (le_div_iff₀ lp).mpr
    calc _ = l*x^2 := mul_comm ..
         _ ≤ p x*x^2 := mul_le_mul_of_nonneg_right (inf'_le p hx) (sq_nonneg _)
         _ ≤ _ := single_le_sum (f := fun y => p y*y^2)
           (fun y hy => mul_nonneg (hp y hy).le (sq_nonneg _)) hx
  let d := (q-2)/2; have dp : 0<d := by dsimp [d]; linarith
  have up : (∑ x ∈ S,p x*|x|^q) ≤ m*(m/l)^d := by
    have sum : m*(m/l)^d=∑ x ∈ S,p x*x^2*(m/l)^d := by rw [← sum_mul]
    rw [sum]; apply sum_le_sum; intro x hx
    have expn : |x|^q=x^2*(x^2)^d := by
      calc |x|^q = |x|^((2:ℝ)+2*d) := by congr 1; dsimp only [d]; ring
           _ = |x|^(2:ℝ)*|x|^((2:ℝ)*d) :=
             rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by positivity)
           _ = _ := by rw [rpow_mul (abs_nonneg _),rpow_two,sq_abs]
    rw [expn, ← mul_assoc]
    apply mul_le_mul_of_nonneg_left (rpow_le_rpow (sq_nonneg _) (cap x hx) dp.le)
    exact mul_nonneg (hp x hx).le (sq_nonneg _)
  have non : 0≤∑ x ∈ S,p x*|x|^q := sum_nonneg fun x hx =>
    mul_nonneg (hp x hx).le (rpow_nonneg (abs_nonneg _) _)
  apply (rpow_le_rpow non up (by positivity : 0≤1/q)).trans_eq
  have qp : 0<q := by linarith
  have e : m*(m/l)^d = m^(1+d)/l^d := by
    rw [div_rpow mn lp.le, ← mul_div_assoc,rpow_add_of_nonneg mn zero_le_one dp.le,rpow_one]
  rw [e,div_rpow (rpow_nonneg mn _) (rpow_nonneg lp.le _), ← rpow_mul mn, ← rpow_mul lp.le]
  have aa : (1+d)*(1/q)=1/2 := by dsimp only [d]; field_simp; ring
  have bb : d*(1/q)=1/2-1/q := by dsimp only [d]; field_simp
  rw [aa,bb,one_div l,inv_rpow lp.le,sqrt_eq_rpow]; ring

end MathlibExt.Complexity
