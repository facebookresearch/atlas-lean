/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **Two representative frequencies identify the common scale of known activation odds.**
Scale the positive odds of each of finitely many labels by $t>0$. From an independently active set
report a uniform member, discarding silence. For two named labels with base odds $a>b>0$, the ratio
of their report frequencies falls strictly from $a/b$ to one. No empty-set mass,
active count or named reports for the other labels are needed. The variable $S$ in
the display ranges over subsets of the remaining labels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits whose coordinate
biases can differ. Calibration of a global activation scale from two representatives without a
silence reading is proved here. -/
theorem censored_active_scale {I : Type*} [Fintype I] (w : I → ℝ)
    (pw : ∀ i, 0 < w i) (a b : ℝ) (pb : 0 < b) (ab : b < a) :
    let W := fun (S : Finset I) => ∏ i∈S,w i
    let report := fun (a b t : ℝ) => ∑ S : Finset I,W S*t^S.card*t*a*
      (1/((S.card:ℝ)+1)+t*b/((S.card:ℝ)+2))
    let ratio := fun t => report a b t/report b a t
    StrictAntiOn ratio (Ioi (0:ℝ)) ∧ ∀ z : ℝ,(∃! t,0<t ∧ ratio t=z) ↔ z∈Ioo 1 (a/b) := by
  classical
  intro W report ratio; have pa := pb.trans ab
  let L := fun t : ℝ => ∑ S : Finset I,W S*t^(S.card+1)/((S.card:ℝ)+1)
  let U := fun t : ℝ => ∑ S : Finset I,W S*t^(S.card+2)/((S.card:ℝ)+2)
  let F := fun t : ℝ => U t/L t; let P := fun t : ℝ => ∑ S : Finset I,W S*t^S.card
  have pos S : 0<W S := prod_pos (fun i _ => pw i)
  have lpos t (ht : 0<t) : 0<L t := sum_pos (fun S _ => by have := pos S; positivity) univ_nonempty
  have upos t (ht : 0<t) : 0<U t := sum_pos (fun S _ => by have := pos S; positivity) univ_nonempty
  have ppos t (ht : 0<t) : 0<P t :=
    sum_pos (fun S _ => mul_pos (pos _) (pow_pos ht _)) univ_nonempty
  have du t : HasDerivAt U (t*P t) t := by
    dsimp only [U,P]; rw [mul_sum]; apply HasDerivAt.fun_sum; intro S _
    convert ((((hasDerivAt_id t).pow (S.card+2)).const_mul (W S)).div_const ((S.card:ℝ)+2)) using 1
    · funext x; rfl
    · dsimp; simp only [Nat.cast_add,Nat.cast_ofNat]; field_simp; ring
  have dl t : HasDerivAt L (P t) t := by
    dsimp only [L,P]; apply HasDerivAt.fun_sum; intro S _
    convert ((((hasDerivAt_id t).pow (S.card+1)).const_mul (W S)).div_const ((S.card:ℝ)+1)) using 1
    · funext x; rfl
    · dsimp; simp only [Nat.cast_add,Nat.cast_one]; field_simp
  have small t (ht : 0<t) : U t<t*L t := by
    dsimp only [U,L]; rw [mul_sum]; apply sum_lt_sum_of_nonempty univ_nonempty; intro S _
    rw [pow_succ t (S.card+1),←mul_div_assoc]
    have e : t*(W S*t^(S.card+1))=W S*(t^(S.card+1)*t) := by ring
    rw [e]; exact div_lt_div_of_pos_left (mul_pos (pos S) (mul_pos (pow_pos ht _) ht))
      (by positivity) (by linarith)
  have large t (ht : 0<t) : t*L t≤2*U t := by
    dsimp only [U,L]; rw [mul_sum,mul_sum]; apply sum_le_sum; intro S _
    rw [pow_succ t (S.card+1),←mul_div_assoc,←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (Nat.cast_nonneg S.card : 0≤(S.card:ℝ))
      (mul_pos (pos S) (mul_pos (pow_pos ht (S.card+1)) ht)).le]
  have dF t (ht : 0<t) : HasDerivAt F _ t := (du t).div (dl t) (lpos t ht).ne'
  have fc : ContinuousOn F (Ioi 0) := fun t ht => (dF t ht).continuousAt.continuousWithinAt
  have inc : StrictMonoOn F (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) fc; intro t ht; rw [interior_Ioi] at ht
    rw [(dF t ht).deriv]; apply div_pos _ (sq_pos_of_pos (lpos t ht))
    nlinarith only [mul_pos (ppos t ht) (sub_pos.mpr (small t ht))]
  have onto y (hy : 0<y) : ∃ t>0,F t=y := by
    have le : F y≤y := (div_le_iff₀ (lpos _ hy)).mpr (small y hy).le
    have hi : y≤F (2*y) := (le_div_iff₀ (lpos _ (by positivity))).mpr (by
      linarith only [large (2*y) (by positivity)])
    obtain ⟨t,ht,h⟩ := intermediate_value_Icc (show y≤2*y by linarith)
      (fc.mono fun x hx => hy.trans_le hx.1) ⟨le,hi⟩
    exact ⟨t,hy.trans_le ht.1,h⟩
  have rep a b t : report a b t=a*(L t+b*U t) := by
    dsimp only [report,L,U]; rw [mul_sum,←sum_add_distrib,mul_sum]; apply sum_congr rfl; intro S _
    rw [pow_succ t (S.card+1),pow_succ t S.card]; ring
  have FP t (p : 0<t) : 0<F t := div_pos (upos t p) (lpos t p)
  let O := fun y : ℝ => a*(1+b*y)/(b*(1+a*y))
  have form t (p : 0<t) : ratio t=O (F t) := by
    dsimp only [ratio,O,F]; rw [rep,rep]; have L0 := lpos t p; have U0 := upos t p
    field_simp
  have down : StrictAntiOn O (Ioi 0) := by
    intro x hx y hy lt; change 0<x at hx; change 0<y at hy
    apply (div_lt_div_iff₀ (by positivity : 0<b*(1+a*y)) (by positivity : 0<b*(1+a*x))).mpr
    nlinarith only [mul_pos (mul_pos pa pb) (mul_pos (sub_pos.mpr ab) (sub_pos.mpr lt))]
  have dec : StrictAntiOn ratio (Ioi 0) := by
    intro x hx y hy l; rw [form x hx,form y hy]; exact down (FP x hx) (FP y hy) (inc hx hy l)
  refine ⟨dec,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨t,⟨pt,rfl⟩,_⟩; rw [form t pt]; have f := FP t pt
    have denom : 0<b*(1+a*F t) := by positivity
    constructor
    · apply (one_lt_div denom).mpr; linarith only [ab]
    · apply (div_lt_div_iff₀ denom pb).mpr
      nlinarith only [mul_pos (mul_pos pa pb) (mul_pos f (sub_pos.mpr ab))]
  · intro hz; let y := (a-z*b)/(a*b*(z-1)); have lo := sub_pos.mpr hz.1
    have py : 0<y := div_pos (sub_pos.mpr ((lt_div_iff₀ pb).mp hz.2)) (mul_pos (mul_pos pa pb) lo)
    obtain ⟨t,pt,e⟩ := onto y py
    have v : ratio t=z := by
      rw [form t pt,e]; apply (div_eq_iff (by positivity : b*(1+a*y)≠0)).mpr
      have x : y*(a*b*(z-1))=a-z*b := div_mul_cancel₀ _ (mul_pos (mul_pos pa pb) lo).ne'
      linear_combination -x
    exact ⟨t,⟨pt,v⟩,fun u h => dec.injOn h.1 pt (h.2.trans v.symm)⟩

end MathlibExt.Probability
