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
open Finset Real
open scoped BigOperators

/-- **A positive two-row law has a unique closest product law in Hellinger distance.**
Write $a_i,b_i$ for the positive square roots of its two rows and put $A=\sum a_i^2$,
$B=\sum b_i^2$, $C=\sum a_ib_i$. The optimal Hellinger affinity is $\sqrt{A+Ct}$, where
$t=(B-A+\sqrt{(A-B)^2+4C^2})/(2C)$. The square roots of the row marginal are the unit
vector in direction $(1,t)$; the column square roots are proportional to $a_i+t b_i$.
The optimum is over all product laws, including those with zero entries.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 1.21, p. 29, expresses finite-law averages with densities. The
Hellinger product fit for a positive two-row law is proved here. -/
theorem two_row_hellinger_product_fit {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (norm : (∑ i, (a i) ^ 2) + (∑ i, (b i) ^ 2) = 1) :
    let A := ∑ i,(a i)^2; let B := ∑ i,(b i)^2; let C := ∑ i,a i*b i
    let t := (B-A+sqrt ((A-B)^2+4*C^2))/(2*C); let e := sqrt (A+C*t)
    let h := (sqrt (1+t^2))⁻¹; let g := fun i => (h*a i+(t*h)*b i)/e
    let valid := fun (u v : ℝ) (z : I → ℝ) => 0≤u ∧ 0≤v ∧ u^2+v^2=1 ∧ (∀ i,0≤z i) ∧ (∑ i,(z i)^2)=1
    let aff := fun u v (z : I → ℝ) => ∑ i,(u*a i+v*b i)*z i
    A+B=1 ∧ valid h (t*h) g ∧ aff h (t*h) g=e ∧ ∀ u v z,valid u v z →
      aff u v z≤e ∧ (aff u v z=e ↔ u=h ∧ v=t*h ∧ z=g) := by
  classical
  intro A B C t e h g valid aff
  have pc : 0<C := sum_pos (fun i _ => mul_pos (pa i) (pb i)) univ_nonempty
  let D := sqrt ((A-B)^2+4*C^2)
  have ds : D^2=(A-B)^2+4*C^2 := Real.sq_sqrt (by positivity)
  have big : A-B<D := by nlinarith only [ds,Real.sqrt_nonneg ((A-B)^2+4*C^2),sq_pos_of_pos pc]
  have pt : 0<t := div_pos (by change 0<B-A+D; linarith) (by positivity)
  have rt : C*t^2+(A-B)*t=C := by
    have eq : t*(2*C)=B-A+D := div_mul_cancel₀ _ (mul_pos (by norm_num) pc).ne'
    have sq := congrArg (fun x : ℝ => x^2) (show D=t*(2*C)-(B-A) by linarith only [eq])
    change D^2=(t*(2*C)-(B-A))^2 at sq
    apply mul_left_cancel₀ (show 4*C≠0 by positivity); nlinarith only [sq,ds]
  have pA : 0<A := sum_pos (fun i _ => sq_pos_of_pos (pa i)) univ_nonempty
  have pe : 0<e := Real.sqrt_pos.mpr (add_pos pA (mul_pos pc pt))
  have es : e^2=A+C*t := Real.sq_sqrt (add_pos pA (mul_pos pc pt)).le
  have ph : 0<h := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs : h^2+(t*h)^2=1 := by
    dsimp only [h]; rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]; field_simp
  have square u v : (∑ i,(u*a i+v*b i)^2)=u^2*A+2*u*v*C+v^2*B := by
    have cell i : (u*a i+v*b i)^2=u^2*(a i)^2+2*u*v*(a i*b i)+v^2*(b i)^2 := by ring
    simp_rw [cell,sum_add_distrib,←mul_sum]; rfl
  have repair u v (unit : u^2+v^2=1) : e^2-(∑ i,(u*a i+v*b i)^2)=C/t*(t*u-v)^2 := by
    rw [square,es]; field_simp [pt.ne']; linear_combination
      (-((A+C*t)*t)) * unit + v^2 * rt
  have opt : (∑ i,(h*a i+(t*h)*b i)^2)=e^2 := by
    have eq := repair h (t*h) hs; rw [sub_self] at eq; linarith
  have gz : (∑ i,(g i)^2)=1 := by
    dsimp only [g]; simp_rw [div_pow,←sum_div,opt,div_self (pow_ne_zero _ pe.ne')]
  have hit : aff h (t*h) g=e := by
    dsimp only [aff,g]; simp_rw [←mul_div_assoc,←sq,←sum_div,opt]; field_simp
  refine ⟨norm,⟨ph.le,(mul_pos pt ph).le,hs,fun i => div_nonneg
    (add_nonneg (mul_pos ph (pa i)).le (mul_pos (mul_pos pt ph) (pb i)).le) pe.le,gz⟩,hit,?_⟩
  rintro u v z ⟨pu,_,unit,_,nz⟩
  let err := fun i => (u*a i+v*b i-e*z i)^2
  have diff : (∑ i,err i)=(∑ i,(u*a i+v*b i)^2)-2*e*aff u v z+e^2 := by
    have cell i : err i=(u*a i+v*b i)^2-2*e*((u*a i+v*b i)*z i)+e^2*(z i)^2 := by dsimp [err]; ring
    simp_rw [cell,sum_add_distrib,sum_sub_distrib,←mul_sum,nz,mul_one]; rfl
  have ge := repair u v unit
  have a0 := sum_nonneg (s := univ) (fun i _ => sq_nonneg (u*a i+v*b i-e*z i))
  change 0≤∑ i,err i at a0; have cost := mul_nonneg (div_pos pc pt).le (sq_nonneg (t*u-v))
  have le : aff u v z≤e := by
    by_contra! gt; nlinarith only [diff,ge,a0,cost,mul_pos pe (sub_pos.mpr gt)]
  refine ⟨le,⟨?_,?_⟩⟩
  · intro eq
    have zero : C/t*(t*u-v)^2=0 := by
      nlinarith only [(show (∑ i,err i)=_ from diff),ge,a0,cost,congrArg (fun x => 2*e*x) eq]
    have vEq : t*u=v := by
      have z0 := (mul_eq_zero.mp zero).resolve_left (div_pos pc pt).ne'; nlinarith only [z0]
    have uEq : u=h := by
      have eqs : u^2*(1+t^2)=h^2*(1+t^2) := by rw [←vEq] at unit; linarith only [unit,hs]
      have e0 := mul_right_cancel₀ (show 1+t^2≠0 by positivity) eqs; nlinarith only [e0,pu,ph]
    have ez : (∑ i,err i)=0 := by rw [eq] at diff; linarith only [diff,ge,zero]
    refine ⟨uEq,by rw [←vEq,uEq],?_⟩; funext i
    have ei := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u*a i+v*b i-e*z i))).mp ez i
      (mem_univ _)
    apply (eq_div_iff pe.ne').mpr; rw [←uEq, vEq]; nlinarith only [ei]
  · rintro ⟨rfl,rfl,rfl⟩; exact hit

end MathlibExt.Probability
