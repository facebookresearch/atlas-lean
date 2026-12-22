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
open Real

/-- **Unsigned correlations around an orthogonal-pair loop have a sharp orientation test.**
Take the first two unit signals as orthogonal axes. Orient the second pair so their
four correlations with those axes are $(a,b)$ and $(c,\pm d)$ with $a,b,c,d>0$.
The second pair must also have unit norms and be orthogonal. The two scalar tests
below classify the feasible loop signs, including the boundary where a projected
vector already has unit norm. Two extra orthogonal axes suffice for each realization.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, the Plancherel formula on p. 26 expresses inner products of cube scores
through their Walsh coordinates. The sign-feasibility test for two orthogonal pairs is proved
here. -/
theorem orthogonal_pair_loop_signs (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (pd : 0 < d) :
    let U := 1-a^2-b^2; let V := 1-c^2-d^2
    let fit := fun e : ℝ => ∃ x y z w : ℝ,
      a^2+b^2+x^2+y^2=1 ∧ c^2+(e*d)^2+z^2+w^2=1 ∧ a*c+b*(e*d)+x*z+y*w=0
    (fit 1 ↔ 0≤U ∧ 0≤V ∧ (a*c+b*d)^2≤U*V) ∧
      (fit (-1) ↔ 0≤U ∧ 0≤V ∧ (a*c-b*d)^2≤U*V) ∧
      (fit (-1) ∧ ¬fit 1 ↔ 0≤U ∧ 0≤V ∧ (a*c-b*d)^2≤U*V ∧ U*V<(a*c+b*d)^2) ∧
      (fit 1 → fit (-1)) := by
  intro U V fit
  have criterion e (ee : e^2=1) : fit e ↔ 0≤U ∧ 0≤V ∧ (a*c+b*(e*d))^2≤U*V := by
    let h := a*c+b*(e*d); have sc : (e*d)^2=d^2 := by rw [mul_pow,ee,one_mul]
    constructor
    · rintro ⟨x,y,z,w,A,B,C⟩; rw [sc] at B
      have u : U=x^2+y^2 := by dsimp only [U]; linarith only [A]
      have v : V=z^2+w^2 := by dsimp only [V]; linarith only [B]
      have k : a*c+b*(e*d)= -(x*z+y*w) := by linarith only [C]
      rw [u,v,k,neg_sq]; exact ⟨by positivity,by positivity,by nlinarith only [sq_nonneg (x*w-y*z)]⟩
    · rintro ⟨u,v,le⟩; change h^2≤U*V at le; rcases eq_or_lt_of_le u with eq|pos
      · rw [←eq,zero_mul] at le; have zero : h=0 := by nlinarith only [le,sq_nonneg h]
        refine ⟨0,0,sqrt V,0,?_,?_,?_⟩
        · dsimp only [U] at eq; linarith only [eq]
        · rw [sc,sq_sqrt v]; dsimp only [V]; ring
        · change h+0*sqrt V+0*0=0; rw [zero]; ring
      · let x := sqrt U; have px : 0<x := sqrt_pos.mpr pos; have x2 : x^2=U := sq_sqrt u
        let z := -h/x; have z2 : z^2=h^2/U := by dsimp only [z]; rw [div_pow,neg_sq,x2]
        have vv : 0≤V-z^2 := by rw [z2,sub_nonneg]; apply (div_le_iff₀ pos).mpr; linarith only [le]
        refine ⟨x,0,z,sqrt (V-z^2),?_,?_,?_⟩
        · rw [x2]; dsimp only [U]; ring
        · rw [sc,sq_sqrt vv]; dsimp only [V]; ring
        · change h+x*(-h/x)+0*_=0; field_simp; ring
  have plus := criterion 1 (by norm_num); have minus := criterion (-1) (by norm_num)
  simp only [one_mul,neg_one_mul,mul_neg,←sub_eq_add_neg] at plus minus
  refine ⟨plus,minus,?_,?_⟩
  · rw [plus,minus]; constructor
    · rintro ⟨⟨u,v,l⟩,h⟩; exact ⟨u,v,l,lt_of_not_ge (fun r => h ⟨u,v,r⟩)⟩
    · rintro ⟨u,v,l,r⟩; exact ⟨⟨u,v,l⟩,fun h => r.not_ge h.2.2⟩
  · intro h; obtain ⟨u,v,l⟩ := plus.mp h; apply minus.mpr; refine ⟨u,v,?_⟩
    nlinarith only [l,mul_pos (mul_pos pa pc) (mul_pos pb pd)]

end MathlibExt.Probability
