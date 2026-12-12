/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open MeasureTheory

/-- **Three raw moments recover the endpoints and peak of a triangular density.**
For a density rising linearly from $a$ to its mode $m$ and then decreasing linearly to
zero at $c$, with $a<m<c$, write $M_j$ for its raw moments. The elementary symmetric
functions of the three knots are $s=3M_1$, $e=s^2-6M_2$, and $h=10M_3-s^3+2se$.
Consequently the density's three ordered knots are the three roots of one cubic. No
endpoint or modal location is assumed known when comparing two moment triples.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31, p. 239, uses uniform random positions to compare three
finite sampling procedures. Reconstruction of the left endpoint, mode and right endpoint of a
strictly triangular density is proved here. -/
theorem triangular_moment_knots (a m c : ℝ) (am : a < m) (mc : m < c) :
    let M := fun (l h r : ℝ) (n : ℕ) => 2/(r-l)*
      ((∫ x in l..h,x^n*(x-l))/(h-l)+(∫ x in h..r,x^n*(r-x))/(r-h))
    let s := 3*M a m c 1; let e := s^2-6*M a m c 2; let h := 10*M a m c 3-s^3+2*s*e
    s=a+m+c ∧ e=a*m+m*c+a*c ∧ h=a*m*c ∧ ∀ l v r,l<v → v<r →
      ((M l v r 1=M a m c 1 ∧ M l v r 2=M a m c 2 ∧ M l v r 3=M a m c 3) ↔
        l=a ∧ v=m ∧ r=c) := by
  intro M s e h
  have form l v r (lv : l<v) (vr : v<r) :
      let S := 3*M l v r 1; let E := S^2-6*M l v r 2; let H := 10*M l v r 3-S^3+2*S*E
      S=l+v+r ∧ E=l*v+v*r+l*r ∧ H=l*v*r := by
    intro S E H
    let F := fun (a b : ℝ) (j : ℕ) => (b^(j+1)-a^(j+1))/(j+1:ℝ)
    have power a b (j : ℕ) : (∫ x in a..b,x^j)=F a b j := by simp [F,integral_pow]
    have calcM j : M l v r j=2/(r-l)*((F l v (j+1)-l*F l v j)/(v-l)+
        (r*F v r j-F v r (j+1))/(r-v)) := by
      have left : (fun x : ℝ => x^j*(x-l))=fun x => x^(j+1)-l*x^j := by funext x; ring
      have right : (fun x : ℝ => x^j*(r-x))=fun x => r*x^j-x^(j+1) := by funext x; ring
      dsimp only [M]; rw [left,right,intervalIntegral.integral_sub,intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        power,power,power,power] <;>
        apply Continuous.intervalIntegrable <;> fun_prop
    have ps := (sub_pos.mpr lv).ne'; have pm := (sub_pos.mpr vr).ne'
    have pr := (sub_pos.mpr (lv.trans vr)).ne'
    have eq1 : S=l+v+r := by
      dsimp only [S]; rw [calcM]; dsimp only [F]; norm_num; field_simp [ps,pm,pr]; ring
    have eq2 : E=l*v+v*r+l*r := by
      dsimp only [E]; rw [eq1,calcM]; dsimp only [F]; norm_num; field_simp [ps,pm,pr]; ring
    refine ⟨eq1,eq2,?_⟩; dsimp only [H]; rw [eq1,eq2,calcM]; dsimp only [F]; norm_num
    field_simp [ps,pm,pr]; ring
  obtain ⟨s1,s2,s3⟩ := form a m c am mc
  refine ⟨s1,s2,s3,fun l v r lv vr => ⟨?_,?_⟩⟩
  · rintro ⟨e1,e2,e3⟩; obtain ⟨t1,t2,t3⟩ := form l v r lv vr
    rw [e1] at t1; rw [e1,e2] at t2; rw [e1,e2,e3] at t3
    have a1 : l+v+r=a+m+c := t1.symm.trans s1
    have a2 : l*v+v*r+l*r=a*m+m*c+a*c := t2.symm.trans s2
    have a3 : l*v*r=a*m*c := t3.symm.trans s3
    have poly (x : ℝ) : (x-l)*(x-v)*(x-r)=(x-a)*(x-m)*(x-c) := by
      linear_combination -x^2*a1+x*a2-a3
    have left : l=a := by
      rcases lt_trichotomy l a with lt|eq|gt
      · have z := poly l; have neg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr lt)
          (sub_neg.mpr (lt.trans am))) (sub_neg.mpr (lt.trans (am.trans mc)))
        nlinarith only [z,neg]
      · exact eq
      · have z := poly a; have neg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr gt)
          (sub_neg.mpr (gt.trans lv))) (sub_neg.mpr (gt.trans (lv.trans vr)))
        nlinarith only [z,neg]
    have last : r=c := by
      rcases lt_trichotomy r c with lt|eq|gt
      · have z := poly c; have pos := mul_pos (mul_pos (sub_pos.mpr ((lv.trans vr).trans lt))
          (sub_pos.mpr (vr.trans lt))) (sub_pos.mpr lt); nlinarith only [z,pos]
      · exact eq
      · have z := poly r; have pos := mul_pos (mul_pos (sub_pos.mpr ((am.trans mc).trans gt))
          (sub_pos.mpr (mc.trans gt))) (sub_pos.mpr gt); nlinarith only [z,pos]
    exact ⟨left,by linarith only [a1,left,last],last⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability
