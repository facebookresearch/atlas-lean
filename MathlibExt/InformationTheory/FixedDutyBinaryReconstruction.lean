/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Binary reconstruction with prescribed output frequency.**
A randomized encoder of a centered finite source must send one with prescribed probability
$h\in(0,1)$. The best squared-error reconstruction is attained by one of two encoders:
assign the ones to an upper tail or to a lower tail, splitting a boundary atom as needed.
Which orientation wins depends on the larger absolute selected first moment, not just on
$h$. The result gives the minimum distortion and the exact decoder penalty for any encoder.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.11, p. 547 (constraints on output probabilities).
Proved here: the two-tail comparison and distortion formula for a real-valued source.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_duty_binary_reconstruction {I : Type*} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (center : ∑ i, p i * x i = 0)
    (h : ℝ) (hh : h ∈ Set.Ioo 0 1) :
    let ok := fun e : I → ℝ => (∀ i,e i ∈ Set.Icc 0 1) ∧ (∑ i,p i*e i)=h
    let B := fun e : I → ℝ => ∑ i,p i*x i*e i
    let V := ∑ i,p i*(x i)^2
    let risk := fun (e : I → ℝ) (a b : ℝ) => ∑ i,p i*(e i*(x i-a)^2+(1-e i)*(x i-b)^2)
    ∀ lo hi : I → ℝ,ok lo → ok hi → ∀ l u : ℝ,
      (∀ i,(x i<l → lo i=1) ∧ (l<x i → lo i=0)) →
      (∀ i,(x i<u → hi i=0) ∧ (u<x i → hi i=1)) →
      IsLeast {v | ∃ e,ok e ∧ ∃ a b,risk e a b=v}
        (V-max ((B lo)^2) ((B hi)^2)/(h*(1-h))) ∧
      ∀ e,ok e → ∀ a b,risk e a b=V-(B e)^2/(h*(1-h))+
        h*(a-B e/h)^2+(1-h)*(b+B e/(1-h))^2 := by
  intro ok B V risk lo hi ol oh l u low high
  have vpos := sub_pos.mpr hh.2
  have calcR e (he : ok e) a b : risk e a b=V-(B e)^2/(h*(1-h))+
      h*(a-B e/h)^2+(1-h)*(b+B e/(1-h))^2 := by
    have pt i : p i*(e i*(x i-a)^2+(1-e i)*(x i-b)^2)=p i*(x i)^2-
        2*(a-b)*(p i*x i*e i)-2*b*(p i*x i)+(a^2-b^2)*(p i*e i)+b^2*p i := by ring
    dsimp only [risk]; simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,center,he.2,mass]
    change V-2*(a-b)*B e-2*b*0+(a^2-b^2)*h+b^2*1=_; field_simp [hh.1.ne',vpos.ne']; ring
  have shift (e f : I → ℝ) (he : ok e) (hf : ok f) t : B e-B f=
      ∑ i,p i*(x i-t)*(e i-f i) := by
    have pt i : p i*(x i-t)*(e i-f i)=(p i*x i*e i-p i*x i*f i)-t*(p i*e i-p i*f i) := by ring
    simp_rw [pt,sum_sub_distrib,←mul_sum]; rw [sum_sub_distrib,he.2,hf.2]; dsimp only [B]; ring
  have span e (he : ok e) : B lo≤B e ∧ B e≤B hi := by
    constructor
    · rw [←sub_nonneg,shift e lo he ol l]; apply sum_nonneg; intro i _; rw [mul_assoc]
      apply mul_nonneg (hp i); rcases lt_trichotomy (x i) l with a|a|a
      · rw [(low i).1 a]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a.le)
          (sub_nonpos.mpr (he.1 i).2)
      · rw [a,sub_self,zero_mul]
      · rw [(low i).2 a,sub_zero]; exact mul_nonneg (sub_nonneg.mpr a.le) (he.1 i).1
    · rw [←sub_nonneg,shift hi e oh he u]; apply sum_nonneg; intro i _; rw [mul_assoc]
      apply mul_nonneg (hp i); rcases lt_trichotomy (x i) u with a|a|a
      · rw [(high i).1 a]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr a.le)
          (sub_nonpos.mpr (he.1 i).1)
      · rw [a,sub_self,zero_mul]
      · rw [(high i).2 a]; exact mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr (he.1 i).2)
  have hit e (he : ok e) : risk e (B e/h) (-B e/(1-h))=V-(B e)^2/(h*(1-h)) := by
    rw [calcR e he]; ring
  refine ⟨⟨?_,?_⟩,calcR⟩
  · rcases le_total ((B lo)^2) ((B hi)^2) with z|z
    · rw [max_eq_right z]; exact ⟨hi,oh,_,_,hit hi oh⟩
    · rw [max_eq_left z]; exact ⟨lo,ol,_,_,hit lo ol⟩
  · rintro _ ⟨e,he,a,b,rfl⟩; rw [calcR e he]; have band := span e he
    have cap : (B e)^2≤max ((B lo)^2) ((B hi)^2) := by
      rcases le_total 0 (B e) with pos|neg
      · exact (sq_le_sq' (by linarith only [pos,band.2]) band.2).trans (le_max_right _ _)
      · apply le_trans _ (le_max_left _ _); nlinarith only [mul_nonneg (sub_nonneg.mpr band.1)
          (show 0≤ -(B lo+B e) by linarith only [neg,band.1])]
    have bound := div_le_div_of_nonneg_right cap (mul_pos hh.1 vpos).le
    linarith only [bound,mul_nonneg hh.1.le (sq_nonneg (a-B e/h)),
      mul_nonneg vpos.le (sq_nonneg (b+B e/(1-h)))]

end InformationTheory
