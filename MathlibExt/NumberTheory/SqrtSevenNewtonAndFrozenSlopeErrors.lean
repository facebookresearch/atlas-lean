/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Newton and frozen-derivative errors for the three-adic square root of seven -/

namespace MetaMathlibExt

/-- **Exact three-adic errors of the first ten Newton and frozen-slope iterates for the square
root of seven.** In $\mathbb{Q}_3$ let $r$ be the square root of $7$ with $|r-1|_3<1$. Put
$a_1=1$ and $a_{n+1}=N(a_n)$, resp. $a_{n+1}=F(a_n)$, where $N(a)=a-(a^2-7)/(2a)$ (Newton)
and $F(a)=a-(a^2-7)/2$ (frozen derivative). For $n=1,\ldots,10$ the respective errors
$|a_n-r|_3$ are $3^{-2^{n-1}}$ and $3^{-n}$.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Examples 5.1 and 6.1, pp. 10, 15, compare the two errors at these ten indices. -/
public theorem sqrt_seven_newton_and_frozen_slope_errors :
    let N (a : ℚ_[3]) := a - (a ^ 2 - 7) / (2 * a)
    let F (a : ℚ_[3]) := a - (a ^ 2 - 7) / 2
    ∃ r : ℚ_[3], r ^ 2 = 7 ∧ ‖r - 1‖ < 1 ∧ ∀ k : Fin 10,
      ‖N^[k.val] 1 - r‖ = (1 / 3 : ℝ) ^ (2 ^ k.val) ∧
      ‖F^[k.val] 1 - r‖ = (1 / 3 : ℝ) ^ (k.val + 1) := by
  let N (a : ℚ_[3]) := a-(a^2-7)/(2*a)
  let F (a : ℚ_[3]) := a-(a^2-7)/2
  let P : Polynomial ℤ := Polynomial.X^2-7
  have two : ‖(2:ℚ_[3])‖=1 := by
    have H := Padic.eq_padicNorm (p:=3) (2:ℚ)
    have J := (padicNorm.nat_eq_one_iff (p:=3) 2).mpr (by decide)
    norm_num only [Nat.cast_ofNat,Rat.cast_ofNat] at H J; rw [H,J]; norm_num
  have three : ‖(3:ℚ_[3])‖=1/3 := by simpa using Padic.norm_p (p:=3)
  have T : ‖(2:ℤ_[3])‖=1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
  have E (x : ℤ_[3]) : P.aeval x=x^2-7 := by simp [P,map_ofNat]
  have D : P.derivative.aeval (1:ℤ_[3])=2 := by simp [P,map_ofNat]
  obtain ⟨z,Z,L,_,_⟩ := hensels_lemma (F:=P) (a:=1) (by
    rw [E,D,T,show (1:ℤ_[3])^2-7= -(3*2) by norm_num,norm_neg,norm_mul,T]
    have H : ‖(3:ℤ_[3])‖=1/3 := by simpa using PadicInt.norm_p (p:=3)
    rw [H]; norm_num)
  rw [D,T] at L; rw [E] at Z
  let r : ℚ_[3] := z
  have R : r^2=7 := by
    change (z:ℚ_[3])^2=7; rw [← PadicInt.coe_pow,sub_eq_zero.mp Z]; norm_cast
  have near : ‖r-1‖<1 := by change ‖((z-1:ℤ_[3]):ℚ_[3])‖<1; rwa [PadicInt.norm_coe]
  have add {a b : ℚ_[3]} (h : ‖a‖<‖b‖) : ‖a+b‖=‖b‖ :=
    (IsNonarchimedean.add_eq_max_of_ne norm_neg Padic.nonarchimedean h.ne).trans (max_eq_right h.le)
  have nr : ‖r‖=1 := by simpa using add (a:=r-1) (b:=1) (by simpa using near)
  have rp : ‖r+1‖=1 := by
    rw [show r+1=(r-1)+2 by ring,add (by rwa [two]),two]
  have er : ‖1-r‖=1/3 := by
    have H := congrArg norm (show (r-1)*(r+1)=3*2 by linear_combination R)
    rw [norm_mul,norm_mul,rp,two,three,mul_one,mul_one] at H; rwa [norm_sub_rev]
  have iterN (k : ℕ) : ‖N^[k] 1-r‖=(1/3:ℝ)^(2^k) := by
    induction k with
    | zero => simpa using er
    | succ k ih =>
      let a := N^[k] 1
      have H : ‖a-r‖<1 := by
        rw [show ‖a-r‖=_ from ih]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      have A : ‖a‖=1 := by simpa [nr] using add (a:=a-r) (b:=r) (by rwa [nr])
      have ne : a≠0 := by intro h; rw [h,norm_zero] at A; exact zero_ne_one A
      rw [Function.iterate_succ_apply']; change ‖N a-r‖=_
      have eq : N a-r=(a-r)^2/(2*a) := by dsimp [N]; field_simp; linear_combination -R
      rw [eq,norm_div,norm_pow,norm_mul,A,two,mul_one,div_one,show ‖a-r‖=_ from ih,
        ← pow_mul,pow_succ 2 k]
  have four : ‖4-r‖=1/9 := by
    have J : ‖(4:ℚ_[3])+r‖=1 := by
      rw [show 4+r=3+(r+1) by ring,add (by rw [three,rp]; norm_num),rp]
    have H := congrArg norm (show (4-r)*(4+r)=3^2 by linear_combination -R)
    rw [norm_mul,J,mul_one,norm_pow,three] at H; norm_num at H; exact H
  have iterF (k : ℕ) : ‖F^[k+1] 1-r‖=(1/3:ℝ)^(k+2) := by
    induction k with
    | zero => change ‖F 1-r‖=_; rw [show F 1=4 by norm_num [F],four]; norm_num
    | succ k ih =>
      let a := F^[k+1] 1
      have H : ‖a-r‖<1/3 := by
        rw [show ‖a-r‖=_ from ih,pow_succ]
        have L := pow_lt_one₀ (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)<1)
          (show k+1≠0 by omega)
        linarith
      have A : ‖2*(1-r)-(a-r)‖=1/3 := by
        rw [show 2*(1-r)-(a-r)= -(a-r)+2*(1-r) by ring,
          add (by rw [norm_neg,norm_mul,two,er,one_mul]; exact H),norm_mul,two,er,one_mul]
      rw [Function.iterate_succ_apply']; change ‖F a-r‖=_
      have eq : F a-r=(a-r)*(2*(1-r)-(a-r))/2 := by dsimp [F]; linear_combination -R/2
      rw [eq,norm_div,norm_mul,A,two,div_one,show ‖a-r‖=_ from ih,← pow_succ]
  refine ⟨r,R,near,fun k ↦ ⟨iterN k.val,?_⟩⟩
  cases h : k.val with
  | zero => simpa using er
  | succ j => exact iterF j

end MetaMathlibExt
