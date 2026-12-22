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
open Finset Set Real
open scoped BigOperators

/-- **All folded second/fourth-moment aliases for a location–scale signal.**
A finite noise law has vanishing first and third moments, unit second moment and
fourth moment $1<c<3$. A folded observation is $|m+sZ|$. At fixed positive second
moment $v$, the noise variance share $t=s^2/v$ may range over $[0,1]$. The standardized
fourth moment follows a concave quadratic with vertex $u=2/(5-c)$. Its range is
$[1,1+4/(5-c)]$. Two different shares fit exactly the same moments precisely when
they reflect about $u$; in particular every value strictly between $c$ and the peak
has two distinct interior fits. No sign of the location can be inferred here.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks about the variance of a squared level-one
cube score. The location-scale ambiguity in the two even moments of a folded reading with fourth
moment below three is proved here. -/
theorem folded_location_scale_aliases {I : Type*} [Fintype I] (w z : I → ℝ) (c : ℝ)
    (mass : (∑ i, w i) = 1) (m1 : (∑ i, w i * z i) = 0) (m2 : (∑ i, w i * z i ^ 2) = 1)
    (m3 : (∑ i, w i * z i ^ 3) = 0) (m4 : (∑ i, w i * z i ^ 4) = c) (hc : c ∈ Set.Ioo 1 3) :
    let E := fun f : I → ℝ => ∑ i,w i*f i
    let H := fun t : ℝ => 1+4*t-(5-c)*t^2; let u := 2/(5-c); let top := 1+4/(5-c)
    (∀ m s : ℝ,E (fun i => |m+s*z i|^2)=m^2+s^2 ∧
      E (fun i => |m+s*z i|^4)=m^4+6*m^2*s^2+c*s^4) ∧
      (∀ v>0,∀ t∈Set.Icc (0:ℝ) 1,let m := sqrt (v*(1-t)); let s := sqrt (v*t)
        m^2+s^2=v ∧ m^4+6*m^2*s^2+c*s^4=v^2*H t) ∧
      H '' Set.Icc 0 1=Set.Icc 1 top ∧ (∀ x y,H x=H y ↔ x=y ∨ x+y=2*u) ∧
      ∀ v∈Set.Ioo c top,∃ x∈Set.Ioo 0 u,∃ y∈Set.Ioo u 1,H x=v ∧ H y=v := by
  classical
  intro E H u top
  have d : 0<5-c := by linarith only [hc.2]
  have pu : 0<u := div_pos (by norm_num) d
  have u1 : u<1 := (div_lt_one d).mpr (by linarith only [hc.2])
  have vertex : H u=top := by dsimp only [H,u,top]; field_simp [d.ne']; ring
  have low : H 0=1 := by simp [H]
  have high : H 1=c := by dsimp only [H]; ring
  have ct : Continuous H := by dsimp only [H]; fun_prop
  have cap t : top-H t=(5-c)*(t-u)^2 := by dsimp only [H,u,top]; field_simp [d.ne']; ring
  refine ⟨?_,?_,Set.Subset.antisymm ?_ ?_,?_,?_⟩
  · intro m s
    have two i : w i*|m+s*z i|^2=m^2*w i+(2*m*s)*(w i * z i)+s^2*(w i * z i^2) := by
      rw [sq_abs]; ring
    have four i : w i*|m+s*z i|^4=m^4*w i+(4*m^3*s)*(w i * z i)+
        (6*m^2*s^2)*(w i * z i^2)+(4*m*s^3)*(w i * z i^3)+s^4*(w i * z i^4) := by
      rw [show |m+s*z i|^4=(|m+s*z i|^2)^2 by ring,sq_abs]; ring
    dsimp only [E]; simp_rw [two,four,sum_add_distrib,←mul_sum,mass,m1,m2,m3,m4]
    constructor <;> ring
  · intro v pv t ht; dsimp
    have a := sq_sqrt (mul_nonneg pv.le (sub_nonneg.mpr ht.2))
    have b := sq_sqrt (mul_nonneg pv.le ht.1)
    dsimp only [H]; have power (x : ℝ) : x^4=(x^2)^2 := by ring
    rw [power,power,a,b]; constructor <;> ring
  · rintro _ ⟨t,ht,rfl⟩; constructor
    · dsimp only [H]; nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_pos.mpr hc.1).le (sq_nonneg t)]
    · linarith only [cap t,mul_nonneg d.le (sq_nonneg (t-u))]
  · intro v hv; obtain ⟨t,ht,e⟩ := intermediate_value_Icc pu.le ct.continuousOn
        (show v∈Icc (H 0) (H u) by rwa [low,vertex]); exact ⟨t,⟨ht.1,ht.2.trans u1.le⟩,e⟩
  · intro x y; have eu : (5-c)*(2*u)=4 := by dsimp only [u]; field_simp [d.ne']; ring
    constructor
    · intro eq; have f : (x-y)*(4-(5-c)*(x+y))=0 := by dsimp only [H] at eq; linear_combination eq
      rcases mul_eq_zero.mp f with z|z; · exact Or.inl (sub_eq_zero.mp z)
      right; apply mul_left_cancel₀ d.ne'; linarith only [z,eu]
    · rintro (rfl|eq); · rfl
      have e := congrArg (fun t => (5-c)*t) eq; dsimp only [H]
      linear_combination -(x-y)*(e.trans eu)
  · intro v hv; have above : H 0<v := by rw [low]; linarith only [hc.1,hv.1]
    have below := hv.2.trans_eq vertex.symm; have right := high.trans_lt hv.1
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc pu.le ct.continuousOn ⟨above.le,below.le⟩
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' u1.le ct.continuousOn ⟨right.le,below.le⟩
    exact ⟨x,⟨hx.1.lt_of_ne (by rintro rfl; linarith),hx.2.lt_of_ne (by rintro rfl; linarith)⟩,
      y,⟨hy.1.lt_of_ne (by rintro rfl; linarith),hy.2.lt_of_ne (by rintro rfl; linarith)⟩,ex,ey⟩

end MathlibExt.Probability
