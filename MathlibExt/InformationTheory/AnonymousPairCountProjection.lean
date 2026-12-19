/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Projecting an anonymous two-bit count law onto independent coins of the same mean.**
A distribution on counts zero, one and two has mean $2m$. Order the two unknown coin
biases as $m-h,m+h$ and keep the count mean fixed. Their closest count law in total
variation has $h=\sqrt{\max(0,m^2-P(2))}$, uniquely. The minimum distance is
$2\max(0,P(2)-m^2)$. Thus counts have an exact independent-coin explanation precisely
when $P(2)\le m^2$. Otherwise the two fitted biases coincide.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1 (total variation).
Proved here: the fixed-mean projection and uniqueness of the ordered biases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem anonymous_pair_count_projection (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (one : a + b + c = 1) :
    let m := b/2+c
    let H := sqrt (max 0 (m^2-c))
    let ok := fun h : ℝ => 0 ≤ h ∧ 0 ≤ m-h ∧ m+h ≤ 1
    let V := fun h : ℝ => let x := m-h; let y := m+h
      (|a-(1-x)*(1-y)| + |b-(x*(1-y)+y*(1-x))| + |c-x*y|)/2
    ok H ∧ V H=2*max 0 (c-m^2) ∧ (V H=0 ↔ c ≤ m^2) ∧
      ∀ h, ok h → V H ≤ V h ∧ (V h=V H ↔ h=H) := by
  intro m H ok V
  have rel : 2*m=b+2*c := by dsimp only [m]; ring
  have mm : 0 ≤ m ∧ m ≤ 1 := by constructor <;> linarith
  have hs : H^2=max 0 (m^2-c) := sq_sqrt (le_max_left _ _)
  have hp : 0 ≤ H := sqrt_nonneg _
  have cap₁ : max 0 (m^2-c) ≤ m^2 := max_le (sq_nonneg _) (by linarith)
  have cap₂ : max 0 (m^2-c) ≤ (1-m)^2 := max_le (sq_nonneg _) (by nlinarith only [ha,one,rel])
  have good : ok H := ⟨hp,by nlinarith only [mm.1,hs,cap₁,hp],
    by nlinarith only [mm.2,hs,cap₂,hp]⟩
  have form h : V h = 2*|c-m^2+h^2| := by
    dsimp only [V]
    have e : a-(1-(m-h))*(1-(m+h))=c-m^2+h^2 := by linarith only [one,rel]
    have d : b-((m-h)*(1-(m+h))+(m+h)*(1-(m-h)))=(-2)*(c-m^2+h^2) := by
      linarith only [rel]
    rw [e,d,abs_mul,show c-(m-h)*(m+h)=c-m^2+h^2 by ring]; norm_num; ring
  have value : V H = 2*max 0 (c-m^2) := by
    rw [form,hs]; by_cases le : c ≤ m^2
    · rw [max_eq_right (sub_nonneg.mpr le),max_eq_left (sub_nonpos.mpr le)]
      rw [show c-m^2+(m^2-c)=0 by ring,abs_zero,mul_zero]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge le)),add_zero,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge le)),
        max_eq_right (sub_nonneg.mpr (le_of_not_ge le))]
  refine ⟨good,value,?_,?_⟩
  · rw [value]; constructor
    · intro e; have h := le_max_right 0 (c-m^2); linarith
    · intro le; rw [max_eq_left (sub_nonpos.mpr le),mul_zero]
  · intro h hh; have pos := hh.1; by_cases low : c ≤ m^2
    · have zero : V H=0 := by rw [value,max_eq_left (sub_nonpos.mpr low),mul_zero]
      have Hsq : H^2=m^2-c := hs.trans (max_eq_right (sub_nonneg.mpr low))
      rw [zero,form]; refine ⟨by positivity,⟨?_,?_⟩⟩
      · intro e; have ab : |c-m^2+h^2|=0 := by linarith
        have d := abs_eq_zero.mp ab; nlinarith only [d,Hsq,pos,hp]
      · rintro rfl; rw [Hsq,show c-m^2+(m^2-c)=0 by ring,abs_zero,mul_zero]
    · have ml := le_of_not_ge low; have Hzero : H=0 := by
        dsimp only [H]; rw [max_eq_left (sub_nonpos.mpr ml),sqrt_zero]
      rw [value,form,Hzero,max_eq_right (sub_nonneg.mpr ml),
        abs_of_nonneg (by nlinarith [sq_nonneg h])]
      constructor
      · nlinarith [sq_nonneg h]
      · constructor <;> intro e <;> nlinarith

end InformationTheory
