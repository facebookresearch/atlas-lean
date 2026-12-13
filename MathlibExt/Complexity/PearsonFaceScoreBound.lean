/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

/-- **An active support face gives the exact worst mean inside a Pearson ball.**
Take a positive reference law on a finite set and a score. On a nonempty candidate face of mass $P$,
write $m,v$ for the conditional mean and variance. If $s>0$ and $m-s$ separates the
face from its complement, set the squared-density budget to $(v+s^2)/(Ps^2)$ (one
plus Pearson divergence). The unique worst density ratio is proportional to the
positive score excess over $m-s$. Its attained score is $m+v/s$. An exact gap
identity separates unused budget, squared distance to the optimizer, and clipping loss.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(c), pp. 37–38, asks for the chi-square distance of a cube
density from uniform in terms of its variance. The sharp score bound on a clipped face of a
finite Pearson ball is proved here. -/
theorem pearson_face_score_bound {I : Type*} [Fintype I] (p x : I → ℝ) (S : Finset I)
    (pp : ∀ i, 0 < p i) (s : ℝ) (ps : 0 < s) (ns : S.Nonempty) :
    let P := ∑ i∈S,p i; let m := (∑ i∈S,p i*x i)/P
    let v := (∑ i∈S,p i*(x i-m)^2)/P; let t := m-s
    (∀ i∈S,t≤x i) → (∀ i∉S,x i≤t) → let A := P*s; let R := (v+s^2)/(P*s^2)
    let w := fun i => max (x i-t) 0/A; let E := fun (f : I → ℝ) => ∑ i,p i*f i
    let V := fun u => E (fun i => (u i)^2); let L := fun u => E (fun i => u i*x i)
    E w=1 ∧ V w=R ∧ L w=m+v/s ∧ ∀ u, (∀ i,0≤u i) → E u=1 → V u≤R →
      L w-L u=A/2*(R-V u+E (fun i => (w i-u i)^2))+E (fun i => u i*max (t-x i) 0) ∧
        L u≤L w ∧ (L u=L w ↔ u=w) := by
  classical
  intro P m v t low high A R w E V L
  have pm : 0<P := sum_pos (fun i _ => pp i) ns; have pa : 0<A := mul_pos pm ps
  have mean : (∑ i∈S,p i*x i)=P*m := by dsimp only [m]; field_simp
  have var : (∑ i∈S,p i*(x i-m)^2)=P*v := by dsimp only [v]; field_simp
  have on i (h : i∈S) : w i=(x i-t)/A := by simp [w,max_eq_left (sub_nonneg.mpr (low i h))]
  have off i (h : i∉S) : w i=0 := by simp [w,max_eq_right (sub_nonpos.mpr (high i h))]
  have face (f : I → ℝ) (zero : ∀ i∉S,f i=0) : ∑ i,f i=∑ i∈S,f i :=
    (sum_subset (subset_univ S) (fun i _ hi => zero i hi)).symm
  have norm : E w=1 := by
    dsimp only [E]; rw [face _ (fun i hi => by simp [off i hi])]
    simp_rw [sum_congr rfl (fun i hi => show p i*w i=p i*x i/A-p i*t/A by rw [on i hi]; ring),
      sum_sub_distrib,←sum_div,←sum_mul,mean]; dsimp only [t,A]; field_simp [pm.ne',ps.ne']; ring
  have rw2 : V w=R := by
    dsimp only [V,E]; rw [face _ (fun i hi => by simp [off i hi])]
    have expand i (hi : i∈S) : p i*(w i)^2=
        (p i*(x i-m)^2+2*s*(p i*x i)-p i*(2*s*m)+p i*s^2)/A^2 := by
      rw [on i hi]; dsimp only [t]; ring
    rw [sum_congr rfl expand,←sum_div]
    simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,mean,var]
    change (P*v+2*s*(P*m)-P*(2*s*m)+P*s^2)/(P*s)^2=R; dsimp only [R]; field_simp; ring
  have cell i : x i=t+A*w i-max (t-x i) 0 := by
    by_cases h : i∈S
    · rw [on i h,max_eq_right (sub_nonpos.mpr (low i h))]; field_simp; ring
    · rw [off i h,max_eq_left (sub_nonneg.mpr (high i h))]; ring
  have own i : w i*max (t-x i) 0=0 := by
    by_cases h : i∈S
    · rw [max_eq_right (sub_nonpos.mpr (low i h)),mul_zero]
    · rw [off i h,zero_mul]
  have formula (u : I → ℝ) (nu : E u=1) :
      L u=t+A*E (fun i => u i*w i)-E (fun i => u i*max (t-x i) 0) := by
    have eq i : p i*(u i*x i)=t*(p i*u i)+A*(p i*(u i*w i))-p i*(u i*max (t-x i) 0) := by
      linear_combination p i*u i*cell i
    dsimp only [L,E] at nu ⊢; simp_rw [eq,sum_sub_distrib,sum_add_distrib,←mul_sum,nu,mul_one]
  have opt : L w=t+A*R := by
    rw [formula w norm,←rw2]; dsimp only [E,V]
    simp only [own,mul_zero,sum_const_zero,sub_zero,pow_two]
  refine ⟨norm,rw2,by rw [opt]; dsimp only [A,R,t]; field_simp [pm.ne',ps.ne']; ring,?_⟩
  intro u pu nu cost
  let B := E (fun i => (w i-u i)^2); let C := E (fun i => u i*max (t-x i) 0)
  have sq : B=R-2*E (fun i => u i*w i)+V u := by
    rw [←rw2]; dsimp only [B,E,V]
    simp_rw [show ∀ i,p i*(w i-u i)^2=p i*(w i)^2-2*(p i*(u i*w i))+p i*(u i)^2 from
      fun i => by ring,sum_add_distrib,sum_sub_distrib,←mul_sum]
  have gap : L w-L u=A/2*(R-V u+B)+C := by rw [opt,formula _ nu,sq]; dsimp only [C]; ring
  have bn : 0≤B := sum_nonneg (fun i _ => mul_nonneg (pp i).le (sq_nonneg _))
  have cn : 0≤C :=
    sum_nonneg (fun i _ => mul_nonneg (pp i).le (mul_nonneg (pu i) (le_max_right ..)))
  refine ⟨gap,by
    nlinarith only [gap,cn,mul_nonneg pa.le (sub_nonneg.mpr cost),mul_nonneg pa.le bn],⟨?_,?_⟩⟩
  · intro same; have zero : B=0 := by
      nlinarith only [gap,same,cn,mul_nonneg pa.le (sub_nonneg.mpr cost),mul_nonneg pa.le bn,pa,bn]
    funext i; have ub := single_le_sum (f := fun j => p j*(w j-u j)^2)
      (fun j _ => mul_nonneg (pp j).le (sq_nonneg _)) (mem_univ i)
    change _≤B at ub; rw [zero] at ub
    by_contra ne
    exact ub.not_gt (mul_pos (pp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))))
  · rintro rfl; rfl

end MathlibExt.Probability
