/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Ordered rates and hidden orientation from a negatively associated two-bit table.**
Two bits are conditionally independent. In one latent orientation their success rates
are $a<b$; in the other the two rates are exchanged. Observe marginal means $x,y$ in
$(0,1)$ with $x\ne y$, and the joint-success probability $z$. An interior orientation
weight and interior rates fit exactly when $z>0$, $1-x-y+z>0$, and $z<xy$. The two
rates are the ordered roots of $t^2-(x+y)t+z$, and the first marginal identifies the
mixing weight uniquely. Thus no third reader or knowledge of a phase weight is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, considers independent bits with distinct biases.
The range and inverse for a randomly oriented pair of these biases are proved here. -/
theorem swapped_phase_pair_inverse (x y z : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (different : x ≠ y) :
    let fit := fun a b t : ℝ => a∈Ioo (0:ℝ) 1 ∧ b∈Ioo (0:ℝ) 1 ∧ a<b ∧ t∈Ioo (0:ℝ) 1 ∧
      x=t*a+(1-t)*b ∧ y=t*b+(1-t)*a ∧ z=t*a*b+(1-t)*b*a
    let d := sqrt ((x+y)^2-4*z)
    let A := (x+y-d)/2; let B := (x+y+d)/2; let T := (B-x)/(B-A)
    ((∃ a b t,fit a b t) ↔ 0<z ∧ 0<1-x-y+z ∧ z<x*y) ∧
      (0<z ∧ 0<1-x-y+z ∧ z<x*y → fit A B T ∧ T≠1/2) ∧
      ∀ a b t,fit a b t → a=A ∧ b=B ∧ t=T := by
  intro fit d A B T
  have inv a b t (f : fit a b t) : a=A ∧ b=B ∧ t=T := by
    obtain ⟨_,_,ab,_,ex,ey,ez⟩ := f
    have s : x+y=a+b := by linarith only [ex,ey]
    have p : z=a*b := by linarith only [ez]
    have root : d=b-a := by
      dsimp only [d]; rw [s,p,show (a+b)^2-4*(a*b)=(b-a)^2 by ring,sqrt_sq (sub_nonneg.mpr ab.le)]
    have aa : a=A := by dsimp only [A]; linarith only [s,root]
    have bb : b=B := by dsimp only [B]; linarith only [s,root]
    refine ⟨aa,bb,?_⟩; dsimp only [T]; rw [←aa,←bb]; apply (eq_div_iff (sub_ne_zero.mpr ab.ne')).mpr
    linarith only [ex]
  have needs a b t (f : fit a b t) : 0<z ∧ 0<1-x-y+z ∧ z<x*y := by
    obtain ⟨pa,pb,lt,pt,ex,ey,ez⟩ := f
    have p : z=a*b := by linarith only [ez]
    have s : x+y=a+b := by linarith only [ex,ey]
    have pos := mul_pos (mul_pos pt.1 (sub_pos.mpr pt.2)) (sq_pos_of_pos (sub_pos.mpr lt))
    refine ⟨p ▸ mul_pos pa.1 pb.1,?_,?_⟩
    · nlinarith only [s,p,mul_pos (sub_pos.mpr pa.2) (sub_pos.mpr pb.2)]
    · rw [ex,ey,p]; nlinarith only [pos]
  have gen (hz : 0<z) (h00 : 0<1-x-y+z) (neg : z<x*y) : fit A B T ∧ T≠1/2 := by
    have discr : 0<(x+y)^2-4*z := by nlinarith only [neg,sq_nonneg (x-y)]
    have pd : 0<d := sqrt_pos.mpr discr; have sq : d^2=(x+y)^2-4*z := sq_sqrt discr.le
    have add : A+B=x+y := by dsimp only [A,B]; ring
    have mul : A*B=z := by dsimp only [A,B]; nlinarith only [sq]
    have ab : A<B := by dsimp only [A,B]; linarith only [pd]
    have Apos : 0<A := by
      by_contra! bad; have h := add_pos hx.1 hy.1
      have ub : 0≤B := by linarith only [bad,add,h]
      nlinarith only [mul,hz,mul_nonpos_of_nonpos_of_nonneg bad ub]
    have Bone : B<1 := by
      by_contra! bad; have h := sub_pos.mpr hx.2; have l := sub_pos.mpr hy.2
      nlinarith only [mul,add,h00,mul_nonpos_of_nonneg_of_nonpos
                            (show 0≤1-A by linarith only [h,l,add,bad]) (sub_nonpos.mpr bad)]
    have inside : (x-A)*(x-B)<0 := by nlinarith only [neg,mul,congrArg (fun t : ℝ => x*t) add]
    rcases mul_neg_iff.mp inside with h|h
    · have ax := sub_pos.mp h.1; have xb := sub_neg.mp h.2
      have pt : T∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr xb) (sub_pos.mpr ab),
        (div_lt_one (sub_pos.mpr ab)).mpr (by linarith only [ax])⟩
      have eq : T*(B-A)=B-x := div_mul_cancel₀ _ (sub_pos.mpr ab).ne'
      refine ⟨⟨⟨Apos,ab.trans Bone⟩,⟨Apos.trans ab,Bone⟩,ab,pt,?_,?_,?_⟩,?_⟩
      · linarith only [eq]
      · linarith only [eq,add]
      · linarith only [mul]
      · intro half; rw [half] at eq; exact different (by linarith only [eq,add])
    · linarith only [h.1,h.2,ab]
  exact ⟨⟨fun ⟨a,b,t,f⟩ => needs a b t f,fun ⟨u,v,w⟩ => ⟨_,_,_,(gen u v w).1⟩⟩,
    fun ⟨u,v,w⟩ => gen u v w,inv⟩

end MathlibExt.Probability
