/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A local norm change in the cubic field of the cube root of two -/

namespace MetaMathlibExt

/-- **Cubing a pure cubic unit crosses the three-adic exponential threshold.**
In $\mathbb Q_3(\sqrt[3]2)$ put $t=\sqrt[3]2$, $\pi=1+t$ and $v=t-1$. Both $\pi$ and
$v-1$ have cubed absolute value $1/3$, whereas $v^3-1=-3tv$ has absolute value $1/3$.
Thus $|v^3-1|_3^2<1/3<|v-1|_3^2$.

Source: K. Conrad, [*Integral solutions of $x^3-2y^3=1$*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/x3-2y3=1.pdf),
§5, Example 5.1 and equation (5.1), p. 7. -/
public theorem three_adic_pure_cubic_unit_crosses_exponential_radius {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[3] K] [IsUltrametricDist K] (_hK : Module.finrank ℚ_[3] K = 3)
    (t : K) (ht : t ^ 3 = 2) : let π := 1 + t; let v := t - 1
    ‖π‖ ^ 3 = 1 / 3 ∧ ‖v - 1‖ ^ 3 = 1 / 3 ∧ v ^ 3 - 1 = -3 * t * v ∧
      ‖v ^ 3 - 1‖ = 1 / 3 ∧ ‖v ^ 3 - 1‖ ^ 2 < 1 / 3 ∧ 1 / 3 < ‖v - 1‖ ^ 2 := by
  let π := 1+t; let v := t-1
  have three : ‖(3:K)‖=1/3 := by
    have H := norm_algebraMap K (3:ℚ_[3]); rw [map_ofNat,norm_one,mul_one] at H
    rw [H]; simpa using Padic.norm_p (p:=3)
  have two : ‖(2:K)‖=1 := by
    have H := norm_algebraMap K (2:ℚ_[3]); rw [map_ofNat,norm_one,mul_one] at H
    have E := Padic.eq_padicNorm (p:=3) (2:ℚ)
    have J := (padicNorm.nat_eq_one_iff (p:=3) 2).mpr (by decide)
    norm_num only [Nat.cast_ofNat,Rat.cast_ofNat] at E J; rw [H,E,J]; norm_num
  have T : ‖t‖=1 := by
    have H := congrArg norm ht; rw [norm_pow,two] at H; nlinarith [sq_nonneg (‖t‖-1),norm_nonneg t]
  have ule := IsUltrametricDist.norm_add_le_max (1:K) t; rw [norm_one,T,max_self] at ule
  have U : ‖π‖≤1 := ule
  have diff : ‖π^2-π‖≤max (‖π‖^2) ‖π‖ := by
    rw [sub_eq_add_neg,← norm_pow,← norm_neg π]; exact IsUltrametricDist.norm_add_le_max _ _
  have cubic : π^3=3*(π^2-π+1) := by dsimp [π]; linear_combination ht
  have h := congrArg norm cubic; rw [norm_pow,norm_mul,three] at h
  have nn := norm_nonneg π
  have U' : ‖π‖^2≤1 := by nlinarith [mul_nonneg nn (sub_nonneg.mpr U)]
  have d := diff.trans (max_le U' U)
  have Z := IsUltrametricDist.norm_add_le_max (π^2-π) (1:K); rw [norm_one,max_eq_right d] at Z
  have small : ‖π‖<1 := by by_contra! H; nlinarith [mul_nonneg (sq_nonneg ‖π‖) (sub_nonneg.mpr H)]
  have add {a b : K} (H : ‖a‖≠‖b‖) := IsNonarchimedean.add_eq_max_of_ne norm_neg
    (fun x y : K ↦ IsUltrametricDist.norm_add_le_max x y) H
  have d' : ‖π^2-π‖<1 := diff.trans_lt (max_lt (by nlinarith) small)
  have O := add (a:=π^2-π) (b:=1) (by simpa using d'.ne)
  rw [norm_one,max_eq_right d'.le] at O; rw [O,mul_one] at h
  have low : 1/3<‖π‖ := by
    nlinarith [mul_nonneg (sq_nonneg ‖π‖) (sub_nonneg.mpr U),
    mul_nonneg nn (sub_nonneg.mpr small.le)]
  have P : ‖v-1‖=‖π‖ := by
    rw [show v-1=π+ -(3:K) by dsimp [v,π]; ring,add (by rw [norm_neg,three]; exact low.ne'),
      norm_neg,three,max_eq_left low.le]
  have V : ‖v‖=1 := by
    rw [show v=(v-1)+1 by ring,add (by rw [P,norm_one]; exact small.ne),P,norm_one,
      max_eq_right small.le]
  have C : v^3-1= -3*t*v := by dsimp [v]; linear_combination ht
  have N : ‖v^3-1‖=1/3 := by rw [C,norm_mul,norm_mul,norm_neg,three,T,V]; ring
  refine ⟨h,(congrArg (fun x : ℝ ↦ x^3) P).trans h,C,N,?_,?_⟩
  · change ‖v^3-1‖^2<_ ; rw [N]; norm_num
  · change _<‖v-1‖^2; rw [P]; nlinarith [mul_pos (sq_pos_of_pos (lt_trans (by norm_num) low))
      (sub_pos.mpr small)]

end MetaMathlibExt
