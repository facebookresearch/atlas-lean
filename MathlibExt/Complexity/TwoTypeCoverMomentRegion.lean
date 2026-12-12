/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two collection-time moments determine two marked probabilities and the idle mass.**
Each independent draw is of type A, type B, or idle, all with positive mass. Stop when
both marked types have appeared. For mean time $m$ and mean triangular number $J$ the
feasible region has a closed lower edge and a strict upper edge. In that region the
formula gives both marked masses up to exchange; equal masses attain the lower edge.
The inputs below are the tail-sum formulas for the two moments.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, uses independent bit trials. The feasible moment
region for collecting both kinds of marked draws despite idle draws is proved here. -/
theorem two_type_cover_moment_region (m J : ℝ) (pm : 0 < m) :
    let fit := fun a b : ℝ => 0<a ∧ 0<b ∧ a+b<1 ∧ 1/a+1/b-1/(a+b)=m ∧
      1/a^2+1/b^2-1/(a+b)^2=J
    let t := sqrt ((1-J/m^2)/2); let s := 1/(m*t); let k := t/(1+t)*s^2
    let u := (s+sqrt (s^2-4*k))/2; let v := (s-sqrt (s^2-4*k))/2
    let ok := 3<m ∧ 7*m^2/9≤J ∧ J<m^2-2
    ((∃ a b,fit a b) ↔ ok) ∧ (ok → fit u v ∧ (u=v ↔ J=7*m^2/9)) ∧
      ∀ a b,fit a b → (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  intro fit t s k u v ok
  have recover a b (h : fit a b) : 0<t ∧ t≤1/3 ∧ 1<m*t ∧ a+b=s ∧ a*b=k ∧ t^2=(1-J/m^2)/2 := by
    obtain ⟨pa,pb,idle,mean,moment⟩ := h; let S := a+b; let P := a*b
    have pS : 0<S := add_pos pa pb; have pP : 0<P := mul_pos pa pb
    have M : m*(P*S)=S^2-P := by dsimp only [S,P]; field_simp at mean; linear_combination -mean
    have V : J*(P^2*S^2)=(S^2-2*P)*S^2-P^2 := by
      dsimp only [S,P]; field_simp at moment; linear_combination -moment
    have mt : 0<m*S := mul_pos pm pS; have product : (1-J/m^2)/2=(1/(m*S))^2 := by
      field_simp [pS.ne',pm.ne']; apply mul_right_cancel₀ (pow_ne_zero 2 pP.ne')
      linear_combination (m*(P*S)+S^2-P)*M-V
    have val : t=1/(m*S) := by dsimp only [t]; rw [product,sqrt_sq (div_pos one_pos mt).le]
    have ss : s=S := by dsimp only [s]; rw [val]; field_simp
    have small : t≤1/3 := by
      rw [val]; apply (div_le_div_iff₀ mt (by norm_num : (0:ℝ)<3)).mpr
      apply (mul_le_mul_iff_left₀ pP).mp
      dsimp only [P,S] at M ⊢; nlinarith only [M,sq_nonneg (a-b)]
    have bound : 1<m*t := by rw [val]; field_simp; exact idle
    have Pk : P=k := by
      dsimp only [k]; rw [ss]
      have e : (1+t)*P=t*S^2 := by rw [val]; field_simp; linear_combination M
      have pt : 0<t := val ▸ div_pos one_pos mt
      field_simp; linear_combination e
    exact ⟨val ▸ div_pos one_pos mt,small,bound,ss.symm,Pk,by rw [val,product]⟩
  have safe (r : 0<t) (small : t≤1/3) (bound : 1<m*t) (e : t^2=(1-J/m^2)/2) : ok := by
    field_simp at e; dsimp only [ok]; refine ⟨?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left small pm.le,bound]
    · nlinarith only [mul_nonneg (sq_nonneg m)
        (mul_nonneg (sub_nonneg.mpr small) (by linarith : 0≤1/3+t)),e]
    · nlinarith only [mul_pos (sub_pos.mpr bound) (by linarith : 0<m*t+1),e]
  have construct (h : ok) : fit u v ∧ (u=v ↔ J=7*m^2/9) := by
    obtain ⟨big,lo,hi⟩ := h
    have rat : 0<(1-J/m^2)/2 := by
      apply div_pos _ (by norm_num); rw [sub_pos,div_lt_one (sq_pos_of_pos pm)]; linarith
    have pt : 0<t := sqrt_pos.mpr rat; have sq : t^2=(1-J/m^2)/2 := sq_sqrt rat.le
    field_simp at sq
    have small : t≤1/3 := by
      by_contra! above; nlinarith only [mul_pos (sq_pos_of_pos pm)
        (mul_pos (sub_pos.mpr above) (by linarith : 0<t+1/3)),sq,lo]
    have above : 1<m*t := by
      by_contra! h; nlinarith only [sq,hi,mul_nonneg (sub_nonneg.mpr h) (by positivity : 0≤1+m*t)]
    have ps : 0<s := div_pos one_pos (mul_pos pm pt)
    have sl : s<1 := (div_lt_one (mul_pos pm pt)).mpr above
    have pk : 0<k := by dsimp only [k]; positivity
    have krel : k*(1+t)=t*s^2 := by dsimp only [k]; field_simp
    have rad : 0≤s^2-4*k := by
      apply nonneg_of_mul_nonneg_right (a := 1+t) _ (by positivity)
      nlinarith only [krel,mul_nonneg (sq_nonneg s) (show 0≤1-3*t by linarith)]
    have dr := sq_sqrt rad; have nroot := sqrt_nonneg (s^2-4*k)
    have uv : u*v=k := by dsimp only [u,v]; linear_combination -dr/4
    have add : u+v=s := by dsimp only [u,v]; ring
    have pu : 0<u := by dsimp only [u]; positivity
    have pv : 0<v := pos_of_mul_pos_right (uv ▸ pk) pu.le
    have ms : m*t*s=1 := by dsimp only [s]; field_simp
    have M : m*(k*s)=s^2-k := by linear_combination m*s*krel+(s^2-k)*ms
    have eJ : J=m^2-2*t^2*m^2 := by linarith only [sq]
    have V : J*(k^2*s^2)=(s^2-2*k)*s^2-k^2 := by
      linear_combination (k*s)^2*eJ+(m*k*s+s^2-k)*M-2*k^2*(m*t*s+1)*ms
    refine ⟨⟨pu,pv,add ▸ sl,?_,?_⟩,?_⟩
    · field_simp; rw [←uv,←add] at M; linear_combination -M
    · field_simp; rw [←uv,←add] at V; linear_combination -V
    · have criterion : u=v ↔ t=1/3 := by
        constructor
        · intro eq; have e : sqrt (s^2-4*k)=0 := by dsimp only [u,v] at eq; linarith only [eq]
          rw [e] at dr; apply mul_left_cancel₀ (sq_pos_of_pos ps).ne'
          linear_combination ((1+t)*dr-4*krel)/3
        · intro eq; rw [eq] at krel; dsimp only [u,v]
          rw [show s^2-4*k=0 by linarith only [krel],sqrt_zero]; ring
      rw [criterion]; constructor
      · intro same; rw [same] at eJ; linarith only [eJ]
      · intro e
        have z : t^2=(1/3:ℝ)^2 := by
          apply mul_left_cancel₀ (sq_pos_of_pos pm).ne'; linear_combination (eJ-e)/2
        exact (sq_eq_sq₀ pt.le (by norm_num)).mp z
  refine ⟨⟨?_,fun h => ⟨u,v,(construct h).1⟩⟩,construct,?_⟩
  · rintro ⟨a,b,h⟩; obtain ⟨p,l,k,_,_,e⟩ := recover _ _ h; exact safe p l k e
  · intro a b h; obtain ⟨p,l,k,A,B,e⟩ := recover _ _ h
    obtain ⟨_,_,_,C,D,_⟩ := recover u v (construct (safe p l k e)).1
    have roots : (a-u)*(a-v)=0 := by linear_combination a*(A-C)-(B-D)
    rcases mul_eq_zero.mp roots with x|x
    · exact Or.inl ⟨sub_eq_zero.mp x,by linarith only [x,A,C]⟩
    · exact Or.inr ⟨sub_eq_zero.mp x,by linarith only [x,A,C]⟩

end MathlibExt.Probability
