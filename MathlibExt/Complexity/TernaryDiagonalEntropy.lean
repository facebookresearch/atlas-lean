/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Maximum-entropy ternary completion at fixed agreement cells and marginals.**
Subtract the three fixed diagonal masses from their row and column totals, leaving
$r_i,c_i$ of equal total mass. Write $x$ for the mass from label zero to label one.
The six remaining cells, in cyclic order $01,12,20,02,10,21$, must be the affine
tuple below. Nonnegativity is exactly $l\le x\le h$. Whenever $l<h$, exactly one
completion maximizes entropy: it is interior and balances the products of the
clockwise and reverse cyclic cells. Diagonal entropy is constant and omitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
one-dimensional ternary completion and interior entropy criterion for prescribed agreement cells
is proved here. -/
theorem ternary_diagonal_entropy (r s t a b c : ℝ) (mass : r + s + t = a + b + c) :
    let v := t-b; let u := s-a+v
    let l := max 0 (max (-u) (-v)); let h := min r (min (a-v) b)
    let A := fun x : ℝ => x*(x+u)*(x+v); let B := fun x : ℝ => (r-x)*(a-v-x)*(b-x)
    let H := fun x => negMulLog x+negMulLog (x+u)+negMulLog (x+v)+negMulLog (r-x)+
      negMulLog (a-v-x)+negMulLog (b-x)
    (∀ x y z d e f : ℝ,(x+d=r ∧ e+y=s ∧ z+f=t ∧ e+z=a ∧ x+f=b ∧ d+y=c ∧
      0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤d ∧ 0≤e ∧ 0≤f) ↔
      x∈Set.Icc l h ∧ y=x+u ∧ z=x+v ∧ d=r-x ∧ e=a-v-x ∧ f=b-x) ∧
      (l<h → ∃ m∈Set.Ioo l h,A m=B m ∧ ∀ x∈Set.Icc l h,
        H x≤H m ∧ (H x=H m ↔ x=m) ∧ (A x=B x ↔ x=m)) := by
  intro v u l h A B H
  have left x : l≤x ↔ 0≤x ∧ 0≤x+u ∧ 0≤x+v := by
    dsimp only [l]; rw [max_le_iff,max_le_iff]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a,by linarith,by linarith⟩
  have right x : x≤h ↔ 0≤r-x ∧ 0≤a-v-x ∧ 0≤b-x := by simp only [h,le_min_iff,sub_nonneg]
  have pos x (hx : x∈Ioo l h) : 0<x ∧ 0<x+u ∧ 0<x+v ∧ 0<r-x ∧ 0<a-v-x ∧ 0<b-x := by
    have p := (left l).mp le_rfl; have q := (right h).mp le_rfl; obtain ⟨lo,hi⟩ := hx
    exact ⟨by linarith only [p.1,lo],by linarith only [p.2.1,lo],by linarith only [p.2.2,lo],
      by linarith only [q.1,hi],by linarith only [q.2.1,hi],by linarith only [q.2.2,hi]⟩
  constructor
  · intro x y z d e f; rw [Set.mem_Icc,left,right]; dsimp only [u,v]
    constructor
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
      refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨⟨⟨x1,x2,x3⟩,x4,x5,x6⟩,h1,h2,h3,h4,h5⟩
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · intro lh
    let F := fun x => A x-B x
    have al : A l=0 := by dsimp only [A,l]; simp only [max_def]; split_ifs <;> ring
    have bh : B h=0 := by dsimp only [B,h]; simp only [min_def]; split_ifs <;> ring
    have bl : 0<B l := by
      have q := (right h).mp le_rfl; dsimp only [B]
      exact mul_pos (mul_pos (by linarith only [q.1,lh]) (by linarith only [q.2.1,lh]))
        (by linarith only [q.2.2,lh])
    have ah : 0<A h := by
      have p := (left l).mp le_rfl; dsimp only [A]
      exact mul_pos (mul_pos (by linarith only [p.1,lh]) (by linarith only [p.2.1,lh]))
        (by linarith only [p.2.2,lh])
    have data : (0:ℝ)∈Icc (F l) (F h) := by dsimp only [F]; rw [al,bh]; constructor <;> linarith
    obtain ⟨m,hm,eq⟩ := intermediate_value_Icc lh.le (f := F) (by dsimp only [F,A,B]; fun_prop) data
    have lo : l<m := hm.1.lt_of_ne (by intro e; rw [←e] at eq; change A l-B l=0 at eq; linarith)
    have hi : m<h := hm.2.lt_of_ne (by intro e; rw [e] at eq; change A h-B h=0 at eq; linarith)
    have mJ : m∈Ioo l h := ⟨lo,hi⟩; have ab : A m=B m := sub_eq_zero.mp eq
    have sign x y (px : x∈Icc l h) (py : y∈Icc l h) (xy : x<y) : F x<F y := by
      obtain ⟨x1,x2,x3⟩ := (left x).mp px.1; obtain ⟨y1,y2,y3⟩ := (right y).mp py.2
      have hA : A x<A y := by
        dsimp only [A]
        apply mul_lt_mul' (mul_le_mul (le_of_lt xy) (by linarith) x2 (by linarith))
          (by linarith) x3 (mul_pos (by linarith) (by linarith))
      have hB : B y≤B x := by
        dsimp only [B]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) y2 (by linarith))
          (by linarith) y3 (mul_nonneg (by linarith) (by linarith))
      dsimp only [F]; linarith only [hA,hB]
    have der x (hx : x∈Ioo l h) : deriv H x=log (B x)-log (A x) := by
      obtain ⟨p1,p2,p3,p4,p5,p6⟩ := pos x hx
      have one := hasDerivAt_id x
      have d1 := (hasDerivAt_negMulLog p1.ne').add ((hasDerivAt_negMulLog p2.ne').comp x
        (one.add_const u))
      have d2 := d1.add ((hasDerivAt_negMulLog p3.ne').comp x (one.add_const v))
      have d3 := d2.add ((hasDerivAt_negMulLog p4.ne').comp x (one.const_sub r))
      have d4 := d3.add ((hasDerivAt_negMulLog p5.ne').comp x (one.const_sub (a-v)))
      have d : HasDerivAt H _ x := d4.add ((hasDerivAt_negMulLog p6.ne').comp x (one.const_sub b))
      rw [d.deriv]; dsimp only [A,B]
      rw [log_mul (mul_pos p4 p5).ne' p6.ne',log_mul p4.ne' p5.ne',
        log_mul (mul_pos p1 p2).ne' p3.ne',log_mul p1.ne' p2.ne']; ring
    have hc : Continuous H := by dsimp only [H]; fun_prop
    have up := strictMonoOn_of_deriv_pos (convex_Icc l m) hc.continuousOn (fun x hx => by
      rw [interior_Icc] at hx; have xJ : x∈Ioo l h := ⟨hx.1,hx.2.trans hi⟩; rw [der _ xJ]
      obtain ⟨p1,p2,p3,_,_,_⟩ := pos x xJ; apply sub_pos.mpr
      apply log_lt_log (mul_pos (mul_pos p1 p2) p3)
      exact sub_neg.mp ((sign x m ⟨xJ.1.le,xJ.2.le⟩ hm hx.2).trans_eq eq))
    have down := strictAntiOn_of_deriv_neg (convex_Icc m h) hc.continuousOn (fun x hx => by
      rw [interior_Icc] at hx; have xJ : x∈Ioo l h := ⟨lo.trans hx.1,hx.2⟩; rw [der _ xJ]
      obtain ⟨_,_,_,p4,p5,p6⟩ := pos x xJ; apply sub_neg.mpr
      apply log_lt_log (mul_pos (mul_pos p4 p5) p6)
      exact sub_pos.mp (eq ▸ sign m x hm ⟨xJ.1.le,xJ.2.le⟩ hx.1))
    refine ⟨m,mJ,ab,fun x hx => ?_⟩
    rcases lt_trichotomy x m with lt|rfl|gt
    · have strict := up ⟨hx.1,lt.le⟩ ⟨lo.le,le_rfl⟩ lt
      exact ⟨strict.le,iff_of_false strict.ne lt.ne,
        iff_of_false (sub_neg.mp ((sign x m hx hm lt).trans_eq eq)).ne lt.ne⟩
    · simp [ab]
    · have strict := down ⟨le_rfl,hi.le⟩ ⟨gt.le,hx.2⟩ gt
      exact ⟨strict.le,iff_of_false strict.ne gt.ne',
        iff_of_false (sub_pos.mp (eq ▸ sign m x hm hx gt)).ne' gt.ne'⟩

end MathlibExt.Probability
