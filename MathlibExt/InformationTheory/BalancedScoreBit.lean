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

/-- **Largest local Fisher information in a balanced one-bit report.**
A finite observation law has weights $w_i$ and mean-zero local scores $s_i$. A randomized
bit reports one with probability $g_i$ at site $i$, constrained to report one half the
time overall. Its Fisher information is $4(\sum_i w_i s_i g_i)^2$. For any weighted median
$m$ of the scores the exact maximum is $(\sum_i w_i|s_i-m|)^2$. One optimum reports one
above the median and zero below, with a common randomization probability on ties that
fills the remaining mass. Median atoms need not have zero probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6.2, pp. 38–39 (local Fisher information).
Proved here: the balanced binary release, its attainable bound and its median tie rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_score_bit {I : Type*} [Fintype I] (w s : I → ℝ) (m : ℝ)
    (hw : ∀ i, 0 ≤ w i) (wm : ∑ i, w i = 1) (mean : ∑ i, w i * s i = 0) :
    let H := ∑ i,if m<s i then w i else 0
    let L := ∑ i,if s i<m then w i else 0
    let t := (1/2-H)/(1-H-L)
    let g := fun i => if m<s i then 1 else if s i<m then 0 else t
    let ok := fun f : I → ℝ => (∀ i,f i ∈ Set.Icc 0 1) ∧ (∑ i,w i*f i)=1/2
    let d := fun f : I → ℝ => ∑ i,w i*s i*f i
    let B := ∑ i,w i*|s i-m|
    H≤1/2 → L≤1/2 → ok g ∧ 2*d g=B ∧ IsGreatest {x | ∃ f,ok f ∧ 4*(d f)^2=x} (B^2) := by
  intro H L t g ok d B hH hL
  have ties : (∑ i,if s i=m then w i else 0)=1-H-L := by
    have pt i : (if s i=m then w i else 0) =
        w i-(if m<s i then w i else 0)-(if s i<m then w i else 0) := by split_ifs <;> grind
    simp_rw [pt,sum_sub_distrib,wm]; rfl
  have tr : t ∈ Set.Icc 0 1 := by
    by_cases zero : 1-H-L=0
    · simp [t,zero,Set.mem_Icc]
    · have pos : 0<1-H-L := lt_of_le_of_ne (by linarith only [hH,hL]) (Ne.symm zero)
      exact ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
  have wt : (1-H-L)*t=1/2-H := by
    by_cases zero : 1-H-L=0
    · rw [zero,zero_mul]; linarith
    · dsimp only [t]; field_simp
  have good : ok g := by
    constructor
    · intro i; dsimp only [g]; split_ifs <;> first | exact tr | norm_num [Set.mem_Icc]
    · have pt i : w i*g i=(if m<s i then w i else 0)+(if s i=m then w i else 0)*t := by
        dsimp only [g]; split_ifs <;> grind
      simp_rw [pt,sum_add_distrib,←sum_mul,ties,wt]; change H+(1/2-H)=_; ring
  have center f (h : ok f) : 2*d f=∑ i,w i*((2*f i-1)*(s i-m)) := by
    have pt i : w i*((2*f i-1)*(s i-m))=2*(w i*s i*f i)-w i*s i-(2*m)*(w i*f i)+m*w i := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,wm,mean,h.2]; dsimp only [d]; ring
  have opt : 2*d g=B := by
    rw [center g good]; apply sum_congr rfl; intro i _; rcases lt_trichotomy (s i) m with h|h|h
    · simp [g,h,not_lt.mpr h.le,abs_of_nonpos (sub_nonpos.mpr h.le)]
    · simp [g,h]
    · simp [g,h,abs_of_nonneg (sub_nonneg.mpr h.le)]; norm_num
  refine ⟨good,opt,⟨⟨g,good,by rw [←opt]; ring⟩,?_⟩⟩
  rintro _ ⟨f,h,rfl⟩
  have one i : |2*f i-1|≤1 := abs_le.mpr ⟨by linarith [(h.1 i).1],by linarith [(h.1 i).2]⟩
  have bound : |2*d f|≤B := by
    rw [center f h]; apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _
    rw [abs_mul,abs_of_nonneg (hw i),abs_mul]; apply mul_le_mul_of_nonneg_left _ (hw i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one i) (abs_nonneg (s i-m))
  have sq := pow_le_pow_left₀ (abs_nonneg _) bound 2; rw [sq_abs] at sq; nlinarith only [sq]

end InformationTheory
