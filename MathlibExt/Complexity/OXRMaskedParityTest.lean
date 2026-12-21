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
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def maskInput {n} (J : Finset (Fin n)) (x y : BoolCube n) (i : Fin n) :=
  !(y i == (if i ∈ J then x i else true))
private lemma masked {n} (S J : Finset (Fin n)) (x y : BoolCube n) :
    cubeChi n S (maskInput J x y) = (-1:ℝ)^S.card * cubeChi n S y * cubeChi n (S ∩ J) x := by
  have bit (i : Fin n) : cubeVal (maskInput J x y i) =
      (-1:ℝ)*cubeVal (y i)*(if i ∈ J then cubeVal (x i) else 1) := by
    by_cases h : i ∈ J <;> cases e : x i <;> cases m : y i <;> norm_num [maskInput,h,e,m]
  simp only [cubeChi,bit,prod_mul_distrib,prod_const]; congr 1
  rw [← prod_filter]; congr 1
private lemma pairAvg {n} (J : Finset (Fin n)) (x : BoolCube n) (f : BoolCube n → ℝ) :
    (𝔼 y, f y*f (maskInput J x y)) =
      ∑ S, ((-1:ℝ)^S.card * boolFourierCoeff n f S^2)*cubeChi n (S ∩ J) x := by
  let c := boolFourierCoeff n f
  have expan y : f (maskInput J x y) =
      ∑ S, ((-1:ℝ)^S.card*c S*cubeChi n (S ∩ J) x)*cubeChi n S y := by
    rw [← sum_boolFourierCoeff_mul_cubeChi f (maskInput J x y)]
    apply sum_congr rfl; intro S _; rw [masked]; dsimp [c]; ring
  simp_rw [expan,mul_sum]; rw [expect_sum_comm]; apply sum_congr rfl; intro S _
  let a := (-1:ℝ)^S.card*c S*cubeChi n (S ∩ J) x
  change (𝔼 y, f y * (a*cubeChi n S y)) = _
  simp_rw [show ∀ y, f y * (a*cubeChi n S y) = a*(f y*cubeChi n S y) by intro y; ring,
    ← mul_expect, ← boolFourierCoeff_eq_expect]; dsimp [a,c]; ring

/-- **Fourier rejection formula for the masked OR-of-XOR test.**
For a sign table $f$ on $n$ Boolean inputs, draw two independent uniform sign vectors $x,y$
and an independent mask $J$ from any finite nonempty uniform seed space. Set $z_i=-x_i y_i$
on $J$ and $z_i=-y_i$ elsewhere. Accept when $f(x)=-1$ or $f(y)\ne f(z)$. Every coordinate
dictator passes on every seed. For a fixed mask, writing $c_S$ for the uniform parity
correlations, rejection is one quarter of $1+c_\varnothing$ plus one quarter of the sum of
$(-1)^{|S|}c_S^2(1_{S\cap J=\varnothing}+c_{S\cap J})$. Averaging over seeds gives the
overall rejection probability. No oddness or balance of the tested table is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.29(b), equation (7.7), p. 201, asks for the OXR acceptance
calculation for odd functions and the specified independent random mask in the argument for
Theorem 7.41. The identity is proved here for every mask drawn as the image of a uniform seed
from a finite nonempty set (so for every mask distribution with rational probabilities, which
includes the source's independent mask when $\delta$ is rational), and for arbitrary sign tables,
including the empty coefficient. -/
theorem oxr_masked_parity_test {n : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (live : R → Finset (Fin n)) (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) :
    let z := fun r (x y : BoolCube n) i => !(y i == (if i ∈ live r then x i else true))
    let fail := fun r g (x y : BoolCube n) => if g x = 1 ∧ g y = g (z r x y) then (1:ℝ) else 0
    let c := boolFourierCoeff n f
    (∀ r (i : Fin n) x y, fail r (fun v => cubeVal (v i)) x y = 0) ∧
      (𝔼 r, 𝔼 x, 𝔼 y, fail r f x y) = (1+c ∅ + 𝔼 r, ∑ S, (-1:ℝ)^S.card*c S^2 *
        ((if S ∩ live r = ∅ then 1 else 0) + c (S ∩ live r)))/4 := by
  classical
  intro z fail c
  constructor
  · intro r i x y
    have always (a b l : Bool) :
        (if cubeVal a = 1 ∧ cubeVal b = cubeVal (!(b == (if l then a else true)))
          then (1:ℝ) else 0) = 0 := by cases a <;> cases b <;> cases l <;> norm_num
    simpa only [fail,z,decide_eq_true_eq] using always (x i) (y i) (decide (i ∈ live r))
  have eq r x y : fail r f x y = ((1+f x)*(1+f y*f (z r x y)))/4 := by
    rcases sign x with a|a <;> rcases sign y with b|b <;> rcases sign (z r x y) with d|d <;>
      norm_num [fail,a,b,d]
  have calcRow r : (𝔼 x, 𝔼 y, fail r f x y) = (1+c ∅ + ∑ S, (-1:ℝ)^S.card*c S^2 *
        ((if S ∩ live r = ∅ then 1 else 0) + c (S ∩ live r)))/4 := by
    have loc U : (𝔼 x, (1+f x)*cubeChi n U x) = (if U=∅ then 1 else 0)+c U := by
      simp_rw [add_mul,one_mul]; rw [expect_add_distrib, ← boolFourierCoeff_eq_expect]
      have e := boolFourierCoeff_const (n := n) 1 U; rw [boolFourierCoeff_eq_expect] at e
      have v : (𝔼 x, cubeChi n U x) = (if U=∅ then 1 else 0) := by simpa using e
      exact congrArg (·+c U) v
    simp_rw [eq,div_eq_mul_inv, ← expect_mul, ← mul_expect,expect_add_distrib,Fintype.expect_const]
    change (𝔼 x, (1+f x)*(1+𝔼 y, f y*f (maskInput (live r) x y))) * _ = _
    rw [show (𝔼 x, (1+f x)*(1+𝔼 y, f y*f (maskInput (live r) x y))) =
      (1+c ∅) + ∑ S, (-1:ℝ)^S.card*c S^2*((if S ∩ live r=∅ then 1 else 0)+c (S ∩ live r)) by
      simp_rw [pairAvg,mul_add,mul_one,mul_sum]; rw [expect_add_distrib,expect_add_distrib,
        Fintype.expect_const,expect_eq_boolFourierCoeff_empty,expect_sum_comm]
      congr 1; apply sum_congr rfl; intro S _
      let b := (-1:ℝ)^S.card * c S^2
      rw [← mul_add]
      change (𝔼 x, (1+f x)*(b*cubeChi n (S ∩ live r) x)) = b*_
      have assoc x : (1+f x)*(b*cubeChi n (S ∩ live r) x) =
          b*((1+f x)*cubeChi n (S ∩ live r) x) := by ring
      simp_rw [assoc, ← mul_expect,loc]]
  simp_rw [calcRow,div_eq_mul_inv, ← expect_mul,expect_add_distrib,Fintype.expect_const]

end BooleanCube
