/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Widely separated exponential references have two best single-exponential Hellinger fits.**
Give equal weight to exponential laws of positive rates $a<b$. Among exponential fits,
mean squared Hellinger loss is minimized by maximizing the sum of the two affinities.
Use $r$ for the fourth root of the reference rate ratio and $x$ for the root fitted
rate divided by the geometric mean of the two root rates. The centered fit $x=1$ is
unique up to $r=1+\sqrt2$. Above that threshold there are exactly two reciprocal
noncentral optimizers, and the centered fit is strictly worse.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up expectations on finite probability
spaces. The constrained Hellinger fit to a two-law family is proved here. -/
theorem exponential_hellinger_split (r : ℝ) (hr : 1 < r) :
    let A := fun x : ℝ => 2*(x*r)/(1+(x*r)^2)+2*(x/r)/(1+(x/r)^2)
    let s := (r-1/r)/2; let k := (r+1/r)/2; let u := s+sqrt (s^2-1)
    (r≤1+sqrt 2 → ∀ x>0,A x≤A 1 ∧ (A x=A 1 ↔ x=1)) ∧
      (1+sqrt 2<r → 1<u ∧ ∀ x>0,A x≤k/s ∧ (A x=k/s ↔ x=u ∨ x=1/u)) := by
  intro A s k u; have pr := zero_lt_one.trans hr; have ps : 0<s := by
    dsimp only [s]; have h := (div_lt_one pr).mpr hr; linarith only [hr,h]
  have pk : 0<k := by dsimp only [k]; positivity
  let C := fun x : ℝ => (x+1/x)/2
  have form x (px : 0<x) : A x=2*k*C x/((C x)^2+s^2) := by
    have d : 0<C x := by dsimp only [C]; positivity
    dsimp only [A,k,C,s]; field_simp; ring
  have one x (px : 0<x) : 1≤C x := by
    dsimp only [C]; apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have id := div_mul_cancel₀ (1:ℝ) px.ne'
    nlinarith only [id,sq_nonneg (x-1),show 0<x by exact px]
  have size : s≤1 ↔ r≤1+sqrt 2 := by
    have t := sq_sqrt (by norm_num : (0:ℝ)≤2); have p := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
    have id := div_mul_cancel₀ (1:ℝ) pr.ne'
    have bound : s≤1 ↔ (r-1)^2≤2 := by
      dsimp only [s]; constructor
      · intro h; nlinarith only [mul_nonneg pr.le (show 0≤2-(r-1/r) by linarith only [h]),id]
      · intro h
        by_contra! no
        nlinarith only [mul_pos pr (show 0<r-1/r-2 by linarith only [no]),h,id]
    rw [bound,←t,sq_le_sq₀ (sub_nonneg.mpr hr.le) p.le,sqrt_sq p.le]
    constructor <;> intro h <;> linarith only [h]
  have single (sm : s≤1) x (px : 0<x) : A x≤A 1 ∧ (A x=A 1 ↔ x=1) := by
    rw [form _ px,form 1 (by norm_num)]; have id : C 1=1 := by norm_num [C]
    rw [id]; have p := one _ px; have d : 0<(C x)^2+s^2 := by positivity
    have den : 0<1^2+s^2 := by positivity
    rw [div_le_div_iff₀ d den,div_eq_div_iff d.ne' den.ne']
    have h := mul_nonneg (sub_nonneg.mpr p) (show 0≤C x-s^2 by
      nlinarith only [p,sm,mul_nonneg ps.le (sub_nonneg.mpr sm),sm])
    have cert : 0≤k*((C x-1)*(C x-s^2)) := mul_nonneg pk.le h
    refine ⟨by nlinarith only [cert],⟨?_,?_⟩⟩
    · intro eq; have zero : k*(C x-1)*(C x-s^2)=0 := by nlinarith only [eq]
      have e : C x=1 := by
        by_contra no
        have big := lt_of_le_of_ne p (Ne.symm no)
        have d2 : s^2≤1 := by nlinarith only [sm,mul_nonneg ps.le (sub_nonneg.mpr sm)]
        exact (mul_pos (mul_pos pk (sub_pos.mpr big)) (sub_pos.mpr (d2.trans_lt big))).ne' zero
      dsimp only [C] at e; field_simp [px.ne'] at e; nlinarith only [e,sq_nonneg (x-1)]
    · rintro rfl; rw [id]
  have double (gt : 1<s) : 1<u ∧ C u=s ∧ ∀ x>0,A x≤k/s ∧ (A x=k/s ↔ x=u ∨ x=1/u) := by
    let d := sqrt (s^2-1); have sq : d^2=s^2-1 := sq_sqrt (by nlinarith only [gt,sq_nonneg (s-1)])
    have pd : 0<d := sqrt_pos.mpr (by nlinarith only [gt,sq_nonneg (s-1)]); have pu : 1<u := by
      dsimp only [u]; linarith only [gt,pd]
    have pair : u*(s-d)=1 := by change (s+d)*(s-d)=1; nlinarith only [sq]
    have inv : 1/u=s-d := (div_eq_iff (zero_lt_one.trans pu).ne').mpr (by linarith only [pair])
    have cu : C u=s := by dsimp only [C]; rw [inv]; change (s+d+(s-d))/2=s; ring
    refine ⟨pu,cu,?_⟩; intro x px; rw [form _ px]; have den : 0<(C x)^2+s^2 := by positivity
    rw [div_le_div_iff₀ den ps,div_eq_div_iff den.ne' ps.ne']
    refine ⟨by nlinarith only [mul_nonneg pk.le (sq_nonneg (C x-s))],?_⟩
    constructor
    · intro eq
      have z : C x=s := by
        by_contra! no
        nlinarith only [eq,mul_pos pk (sq_pos_of_ne_zero (sub_ne_zero.mpr no))]
      have roots : (x-u)*(x-(s-d))=0 := by
        dsimp only [C] at z
        field_simp [px.ne'] at z
        dsimp only [u]
        change (x-(s+d))*(x-(s-d))=0
        nlinarith only [z,sq]
      rw [inv]; exact (mul_eq_zero.mp roots).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl|rfl)
      · rw [cu]; ring
      · have cg : C (1/u)=s := by dsimp only [C]; rw [one_div_one_div,add_comm]; exact cu
        rw [cg]; ring
  refine ⟨fun h => single (size.mpr h),?_⟩; intro large
  obtain ⟨pu,_,rule⟩ := double (lt_of_not_ge (mt size.mp (not_le.mpr large)))
  exact ⟨pu,rule⟩

end MathlibExt.Probability
