/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Unequal inspection reliabilities admit one off-center placement with redundant order tags.**
Inspect a uniform event time on $[0,1]$ at $x$ and $x+g$ with fixed $0<g<1$. Independently
flip the two binary answers with probabilities $0<p<q<1/2$. When only the number of positive
reports is kept, the two different one-positive reports are merged. There is exactly one
interior placement where their posterior means coincide, so discarding order costs no
squared prediction accuracy. It lies strictly before the centered placement $(1-g)/2$.
In the formula below the regional moments are doubled, which does not change equality.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.17, p. 668, poses prediction of incidence from inspections.
Proved here: existence, uniqueness and direction of the count-sufficient placement.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem discordance_neutral_inspection_pair (g p q : ℝ) (gi : g ∈ Ioo (0 : ℝ) 1)
    (pp : 0 < p) (pq : p < q) (qh : q < 1 / 2) :
    let h := 1-g
    let M := fun x a b c : ℝ =>
      (x*a*x+g*b*(2*x+g)+(h-x)*c*(1+x+g))/(x*a+g*b+(h-x)*c)
    let u := p*(1-q); let v := (1-p)*q
    let lo := fun x => M x u ((1-p)*(1-q)) v; let hi := fun x => M x v (p*q) u
    ∃ z∈Ioo (0:ℝ) (h/2),lo z=hi z ∧ ∀ x∈Ioo (0:ℝ) h,lo x=hi x ↔ x=z := by
  intro h M u v lo hi
  have gp := gi.1; have hp : 0<h := sub_pos.mpr gi.2
  have qp := pp.trans pq; have pu : p<1 := by linarith only [pq,qh]
  have qu : q<1 := by linarith only [qh]
  have up := mul_pos pp (sub_pos.mpr qu)
  have vp := mul_pos (sub_pos.mpr pu) qp; let A := q*(1-q)*(1-2*p)
  let B := p*(1-p)*(1-2*q); let C := v^2-u^2
  have ap : 0<A := mul_pos (mul_pos qp (sub_pos.mpr qu)) (by linarith only [pq,qh])
  have bp : 0<B := mul_pos (mul_pos pp (sub_pos.mpr pu)) (by linarith only [qh])
  have cp : 0<C :=
    sub_pos.mpr ((sq_lt_sq₀ up.le vp.le).mpr (by change p*(1-q)<(1-p)*q; linarith only [pq]))
  have ba : B<A := by
    dsimp only [A,B]; nlinarith only [mul_pos (sub_pos.mpr pq)
      (add_pos (mul_pos (sub_pos.mpr pu) (sub_pos.mpr qu)) (mul_pos pp qp))]
  let F := fun x : ℝ => A*g*x*(x+g)-B*g*(h-x)*(1-x)+C*(1+g)*x*(h-x)
  have root x (xi : x∈Ioo (0:ℝ) h) : lo x=hi x ↔ F x=0 := by
    have yp := sub_pos.mpr xi.2; have xp := xi.1
    have a := mul_pos (sub_pos.mpr pu) (sub_pos.mpr qu); have b := mul_pos pp qp
    dsimp only [lo,hi,M]; rw [div_eq_div_iff (by positivity) (by positivity)]
    dsimp only [F,C,A,B,u,v,h]; constructor <;> intro e <;> linear_combination e
  have f₀ : F 0<0 := by
    dsimp only [F]; simp only [mul_zero,zero_add,sub_zero,zero_mul,add_zero,mul_one,zero_sub]
    exact neg_neg_of_pos (mul_pos (mul_pos bp gp) hp)
  have f₁ : 0<F (h/2) := by
    have e : F (h/2)=(A-B)*g*(h/2)*(h/2+g)+C*(1+g)*(h/2)^2 := by dsimp only [F,h]; ring
    rw [e]; have j := sub_pos.mpr ba; positivity
  have c : Continuous F := by dsimp only [F]; fun_prop
  obtain ⟨z,zi,hit⟩ := intermediate_value_Icc (by linarith only [hp] : 0≤h/2) c.continuousOn
    ⟨f₀.le,f₁.le⟩
  have zp := lt_of_le_of_ne zi.1 (by rintro rfl; linarith only [f₀,hit])
  have zh := lt_of_le_of_ne zi.2 (by rintro rfl; linarith only [f₁,hit])
  let K := fun x : ℝ => A*g/(h-x)-B*g/x+(B-A)*g+C*(1+g)
  have prod x (xi : x∈Ioo (0:ℝ) h) : K x*(x*(h-x))=F x := by
    have n := xi.1.ne'; have m := (sub_pos.mpr xi.2).ne'
    dsimp only [K,F]; field_simp; dsimp only [h]; ring
  have same x (xi : x∈Ioo (0:ℝ) h) : F x=0 ↔ K x=0 := by
    rw [←prod x xi]; exact mul_eq_zero.trans (or_iff_left (mul_pos xi.1 (sub_pos.mpr xi.2)).ne')
  have inc : StrictMonoOn K (Ioo (0:ℝ) h) := by
    intro x hx y hy xy
    have s := div_lt_div_of_pos_left (mul_pos ap gp) (sub_pos.mpr hy.2) (sub_lt_sub_left xy h)
    have t := div_lt_div_of_pos_left (mul_pos bp gp) hx.1 xy; dsimp only [K]; linarith only [s,t]
  have zmem : z∈Ioo (0:ℝ) h := ⟨zp,by linarith only [zh,hp]⟩
  refine ⟨z,⟨zp,zh⟩,(root z zmem).mpr hit,?_⟩; intro x hx; constructor
  · intro e
    exact inc.injOn hx zmem (((same x hx).mp ((root x hx).mp e)).trans ((same z zmem).mp hit).symm)
  · intro e; rw [e]; exact (root z zmem).mpr hit

end InformationTheory
