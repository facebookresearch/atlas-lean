/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset

/-- **Remote block distortion reduces exactly to posterior single-letter distortion, for
product posteriors.**
Let $I$ be a finite coordinate set, $X$ and $Y$ finite alphabets, and $K : Y \to X \to \mathbb{R}$
a kernel whose rows sum to $1$, $\sum_x K(y,x) = 1$ for every $y$. Give each observation word
$y \in Y^I$ a real weight $v(y)$, and give the pair of a hidden word $x \in X^I$ and $y$ the
joint weight $v(y)\prod_i K(y_i,x_i)$: given $y$, the hidden word has the product of the
coordinate laws $K(y_i,\cdot)$, not an arbitrary law with these coordinate marginals. A code
encodes the whole observation word into a message of an arbitrary type $M$ and decodes the
message to a reconstruction word in $Z^I$, for an arbitrary type $Z$. For any real letter loss
$d : X \to Z \to \mathbb{R}$, the joint-weighted sum of the total hidden-letter loss
$\sum_i d(x_i, z_i)$ of the reconstruction $z$ of $y$ equals the $v$-weighted sum of
$\sum_i \tilde d(y_i, z_i)$, where $\tilde d(y,z) = \sum_x K(y,x)\,d(x,z)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.17, remote-source formula and posterior distortion, p.
548. This is the finite-block cost identity behind the exercise's posterior-loss hint, proved
here for product posteriors; it is not the rate-distortion formula of the exercise.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem remote_distortion_reduction {I X Y Z M : Type*} [Fintype I] [DecidableEq I]
    [Fintype X] [Fintype Y] (K : Y → X → ℝ) (v : (I → Y) → ℝ) (kn : ∀ y, ∑ x, K y x = 1)
    (d : X → Z → ℝ) (encode : (I → Y) → M) (decode : M → I → Z) :
    let joint := fun (x : I → X) y => v y * ∏ i, K (y i) (x i)
    let eff := fun y z => ∑ x, K y x * d x z
    (∑ y, ∑ x, joint x y * ∑ i, d (x i) (decode (encode y) i)) =
      ∑ y, v y * ∑ i, eff (y i) (decode (encode y) i) := by
  classical
  intro joint eff
  apply sum_congr rfl; intro y _
  dsimp only [joint,eff]; simp_rw [mul_assoc,← mul_sum]; congr 1
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
  let t := fun j x => if j=i then K (y j) x * d x (decode (encode y) i) else K (y j) x
  have factor (x : I → X) : (∏ j, t j (x j)) =
      (∏ j, K (y j) (x j))*d (x i) (decode (encode y) i) := by
    have e j : t j (x j) = K (y j) (x j) * (if j=i then d (x j) (decode (encode y) i) else 1) := by
      by_cases h : j=i <;> simp [t,h]
    simp_rw [e,prod_mul_distrib]; simp
  simp_rw [← factor]; rw [← Fintype.prod_sum]
  have e j : (∑ x, t j x) = if j=i then ∑ x, K (y i) x * d x (decode (encode y) i) else 1 := by
    by_cases h : j=i <;> simp [t,h,kn]
  simp_rw [e]; simp

end InformationTheory
