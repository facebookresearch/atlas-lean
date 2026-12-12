/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Four directed odds contrasts leave a point or an interval of reporting fidelities.**
Compare positive strengths on four cyclic edges, with signed contrast $g(a-b)/(a+b)$
under one common nontrivial symmetric response flip. Each magnitude must be smaller
than the fidelity. The sole remaining constraint is a quadratic in that fidelity:
when the contrasts and their triple products both sum to zero every strictly interior
fidelity above the largest magnitude works. Each fit determines all relative strengths.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, works with bits of possibly different biases. The
calibration of a positive-strength comparison cycle with common unknown report fidelity is
proved here. -/
theorem four_cycle_comparison_fidelity (w x y z : ℝ) :
    let S := w+x+y+z; let T := w*x*y+w*x*z+w*y*z+x*y*z
    let edge := fun g a b : ℝ => g*(a-b)/(a+b)
    let fit := fun g a b c : ℝ => g<1 ∧ 0<a ∧ 0<b ∧ 0<c ∧
      edge g 1 a=w ∧ edge g a b=x ∧ edge g b c=y ∧ edge g c 1=z
    ∀ g>0,let odds := fun u : ℝ => (g-u)/(g+u)
      let A := odds w; let B := A*odds x; let C := B*odds y
      let bound := max (max |w| |x|) (max |y| |z|)<g
      ((∃ a b c,fit g a b c) ↔ g<1 ∧ bound ∧ (if S=0 then T=0 else g^2= -T/S)) ∧
        ∀ a b c,fit g a b c → a=A ∧ b=B ∧ c=C := by
  intro S T edge fit g pg odds A B C bound
  have mag a b (pa : 0<a) (pb : 0<b) : |edge g a b|<g := by
    dsimp only [edge]; rw [abs_div,abs_mul,abs_of_pos pg,abs_of_pos (add_pos pa pb),
      div_lt_iff₀ (add_pos pa pb)]; have h : |a-b|<a+b := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact mul_lt_mul_of_pos_left h pg
  have identity a b v (pa : 0<a) (pb : 0<b) (mv : |v|<g) : edge g a b=v ↔ b=a*odds v := by
    have plus : 0<g+v := by linarith only [(abs_lt.mp mv).1]
    change g*(a-b)/(a+b)=v ↔ b=a*((g-v)/(g+v)); rw [div_eq_iff (add_pos pa pb).ne']
    rw [←mul_div_assoc,eq_div_iff plus.ne']; constructor <;> intro e <;> linarith only [e]
  have pre a b c (h : fit g a b c) : g<1 ∧ bound ∧ a=A ∧ b=B ∧ c=C ∧ 1=c*odds z := by
    obtain ⟨hg,pa,pb,pc,l,m,n,r⟩ := h
    have W := mag 1 a one_pos pa; rw [l] at W; have X := mag a b pa pb; rw [m] at X
    have Y := mag b c pb pc; rw [n] at Y; have Z := mag c 1 pc one_pos; rw [r] at Z
    have aa : a=A := by simpa only [one_mul] using (identity _ _ _ one_pos pa W).mp l
    have bb : b=B := by dsimp only [B]; rw [←aa]; exact (identity _ _ _ pa pb X).mp m
    have cc : c=C := by dsimp only [C]; rw [←bb]; exact (identity _ _ _ pb pc Y).mp n
    exact ⟨hg,max_lt (max_lt W X) (max_lt Y Z),aa,bb,cc,(identity _ _ _ pc one_pos Z).mp r⟩
  have closed (h : bound) : 1=C*odds z ↔ (if S=0 then T=0 else g^2= -T/S) := by
    change max (max |w| |x|) (max |y| |z|)<g at h; simp only [max_lt_iff] at h
    have plus {v : ℝ} (hv : |v|<g) : 0<g+v := by linarith only [(abs_lt.mp hv).1]
    have p1 := plus h.1.1; have p2 := plus h.1.2; have p3 := plus h.2.1; have p4 := plus h.2.2
    have prodEq : 1=C*odds z ↔ (g+w)*(g+x)*(g+y)*(g+z)=(g-w)*(g-x)*(g-y)*(g-z) := by
      dsimp only [C,B,A,odds]; field_simp [p1.ne',p2.ne',p3.ne',p4.ne']
    rw [prodEq]; have e : (g+w)*(g+x)*(g+y)*(g+z)-(g-w)*(g-x)*(g-y)*(g-z)=2*g*(g^2*S+T) := by
      dsimp only [S,T]; ring
    rw [←sub_eq_zero,e,mul_eq_zero,or_iff_right (mul_pos (by norm_num : (0:ℝ)<2) pg).ne']
    by_cases zero : S=0
    · simp [zero]
    · simp only [zero,ite_false]; rw [eq_div_iff zero]
      constructor <;> intro eq <;> linarith only [eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨a,b,c,h⟩; obtain ⟨hg,l,_,_,r,last⟩ := pre _ _ _ h
    exact ⟨hg,l,(closed l).mp (r ▸ last)⟩
  · rintro ⟨hg,l,r⟩; have last := (closed l).mpr r
    change max (max |w| |x|) (max |y| |z|)<g at l; simp only [max_lt_iff] at l
    have pos {v : ℝ} (h : |v|<g) : 0<odds v := by
      apply div_pos (sub_pos.mpr (abs_lt.mp h).2); linarith only [(abs_lt.mp h).1]
    have pa := pos l.1.1; have pb : 0<B := mul_pos pa (pos l.1.2)
    have pc : 0<C := mul_pos pb (pos l.2.1)
    exact ⟨A,B,C,hg,pa,pb,pc,(identity _ _ _ one_pos pa l.1.1).mpr (one_mul A).symm,
      (identity _ _ _ pa pb l.1.2).mpr rfl,(identity _ _ _ pb pc l.2.1).mpr rfl,
      (identity _ _ _ pc one_pos l.2.2).mpr last⟩
  · intro a b c f; obtain ⟨_,_,l,m,n,_⟩ := pre _ _ _ f; exact ⟨l,m,n⟩

end MathlibExt.Probability
