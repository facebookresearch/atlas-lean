/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Four extended dyadic absolute values in the field of square root of two -/

namespace MetaMathlibExt

/-- **Four extended dyadic absolute values in $\mathbb Q_2(\sqrt2)$.**
Let $K$ be a normed field that is a normed algebra over $\mathbb Q_2$ (so its absolute value
extends the standard absolute value of $\mathbb Q_2$), with an ultrametric absolute value and of
dimension $2$ over $\mathbb Q_2$, and let $t\in K$ satisfy $t^2=2$, so that $K=\mathbb Q_2(t)$
is $\mathbb Q_2(\sqrt2)$. The squares of the absolute values of $1+t$, $2+t$, $3+2t$ and $4+2t$
are respectively $1,1/2,1,1/8$. The degree hypothesis records the source's setting
$K=\mathbb Q_2(\sqrt2)$; the computation does not use it and holds in any ultrametric normed
field extension of $\mathbb Q_2$ containing a square root of $2$.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
Example 17.1.4, p. 175, computes the four absolute values numerically. The exact squared
values are derived here. -/
public theorem ramified_dyadic_sqrt_two_four_absolute_values {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[2] K] [IsUltrametricDist K] (_hK : Module.finrank ℚ_[2] K = 2)
    (t : K) (ht : t ^ 2 = 2) :
    ‖1 + t‖ ^ 2 = 1 ∧ ‖2 + t‖ ^ 2 = 1 / 2 ∧ ‖3 + 2 * t‖ ^ 2 = 1 ∧
      ‖4 + 2 * t‖ ^ 2 = 1 / 8 := by
  have two : ‖(2:K)‖=1/2 := by
    have E := norm_algebraMap K (2 : ℚ_[2]); rw [map_ofNat,norm_one,mul_one] at E
    rw [E]; simpa using Padic.norm_p (p:=2)
  have T : ‖t‖^2=1/2 := by rw [← norm_pow,ht,two]
  have small : ‖t‖ < 1 := by nlinarith [norm_nonneg t]
  have U : ‖1+t‖=1 := by
    rw [IsNonarchimedean.add_eq_max_of_ne (f:=fun z : K ↦ ‖z‖) norm_neg
      (fun x y ↦ IsUltrametricDist.norm_add_le_max x y) (by simpa using small.ne'),
      norm_one,max_eq_left small.le]
  have V : ‖2+t‖^2=1/2 := by
    rw [show (2:K)+t=t*(1+t) by linear_combination -ht,norm_mul,U,mul_one,T]
  refine ⟨by rw [U,one_pow],V,?_,?_⟩
  · rw [show (3:K)+2*t=(1+t)^2 by linear_combination -ht,norm_pow,U]; norm_num
  · rw [show (4:K)+2*t=2*(2+t) by ring,norm_mul,mul_pow,two,V]; norm_num

end MetaMathlibExt
