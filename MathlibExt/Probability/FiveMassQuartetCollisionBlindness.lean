/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deleting one of five labels before a collision audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan relates collision to two independent source draws. Reciprocal reweighting and
the sharp count of blind deletions are local questions.
-/

@[expose] public section
namespace MathlibExt.Probability.FiveMassQuartetCollisionBlindness

/-- **Two-draw collision after restriction to four named positive masses.**
Divide the sum of their squares by the square of their total. Replacing
all four entries by their reciprocals before this normalization gives the
corresponding audit of the reciprocal source; no original total is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan uses the probability that independent draws coincide. Here the admissible
labels change between audits. -/
noncomputable def hit (a b c d : ℝ) := (a^2+b^2+c^2+d^2)/(a+b+c+d)^2

private theorem criterion (a b c d : ℝ) (p : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) :
    hit a b c d=hit a⁻¹ b⁻¹ c⁻¹ d⁻¹ ↔ a*d=b*c := by
  have pb := p.trans ab; have pc := pb.trans bc; have pd := pc.trans cd
  let E := a*b+a*c+a*d+b*c+b*d+c*d
  have pe : 0<E := by dsimp [E]; positivity
  have e1 : a*b<c*d := mul_lt_mul_of_pos_right (ab.trans bc) pb |>.trans
      (mul_lt_mul_of_pos_left (bc.trans cd) pc)
  have e2 : a*c<b*d := (mul_lt_mul_of_pos_right ab pc).trans (mul_lt_mul_of_pos_left cd pb)
  have sum : 0<a+b+c+d := by positivity
  have big : 0<b*c*d+a*c*d+a*b*d+a*b*c := by positivity
  have inv : hit a⁻¹ b⁻¹ c⁻¹ d⁻¹=hit (b*c*d) (a*c*d) (a*b*d) (a*b*c) := by
    unfold hit; field_simp [p.ne',pb.ne',pc.ne',pd.ne',big.ne']
  rw [inv]; unfold hit; rw [div_eq_div_iff (pow_ne_zero _ sum.ne') (pow_ne_zero _ big.ne')]
  have alg : (a^2+b^2+c^2+d^2)*(b*c*d+a*c*d+a*b*d+a*b*c)^2-
      ((b*c*d)^2+(a*c*d)^2+(a*b*d)^2+(a*b*c)^2)*(a+b+c+d)^2=
      2*E*(a*b-c*d)*(a*c-b*d)*(a*d-b*c) := by dsimp [E]; ring
  constructor
  · intro h; rw [h,sub_self] at alg
    rcases mul_eq_zero.mp alg.symm with z|z
    · exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pe.ne')
        (sub_ne_zero.mpr e1.ne)) (sub_ne_zero.mpr e2.ne)) z)
    · exact sub_eq_zero.mp z
  · intro h; rw [h,sub_self,mul_zero] at alg; exact sub_eq_zero.mp alg

/-- **Three blind punctures are possible exactly for five geometrically spaced masses.**
Parameterize five strictly increasing masses by their first mass and the four
successive ratios, each above one. A puncture is blind if normalizing on the
remaining four labels gives equal collision for the original and reciprocal
weights. At most three punctures are blind. Attainment forces all four ratios
to agree and then precisely the first, third and fifth omissions are blind.
This compares reciprocal sources only, not all sources fitting the readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, p. 180. Vadhan relates collision to drawing a source twice. The overlapping four-label
restrictions, and the sharp deletion count, are imposed here. -/
theorem extremal (a r s t u : ℝ) (pa : 0 < a) (pr : 1 < r) (ps : 1 < s)
    (pt : 1 < t) (pu : 1 < u) :
    let b := a*r; let c := b*s; let d := c*t; let e := d*u
    let blind := fun a b c d ↦ hit a b c d=hit a⁻¹ b⁻¹ c⁻¹ d⁻¹
    let marks := [blind b c d e,blind a c d e,blind a b d e,blind a b c e,blind a b c d]
    let k := (marks.filter fun P ↦ @decide P (Classical.propDecidable P)).length
    k≤3 ∧ (k=3 ↔ r=s ∧ s=t ∧ t=u) ∧ (k=3 → marks=[True,False,True,False,True]) := by
  classical
  intro b c d e blind marks k
  have ab : a<b := lt_mul_of_one_lt_right pa pr
  have pb := pa.trans ab; have bc : b<c := lt_mul_of_one_lt_right pb ps
  have pc := pb.trans bc; have cd : c<d := lt_mul_of_one_lt_right pc pt
  have pd := pc.trans cd; have de : d<e := lt_mul_of_one_lt_right pd pu
  have eqs : marks=[u=s,u=r*s,u=r,t*u=r,t=r] := by
    dsimp only [marks,blind]; rw [propext (criterion _ _ _ _ pb bc cd de),
      propext (criterion _ _ _ _ pa (ab.trans bc) cd de),propext (criterion _ _ _ _ pa ab
          (bc.trans cd) de),
      propext (criterion _ _ _ _ pa ab bc (cd.trans de)),propext (criterion _ _ _ _ pa ab bc cd)]
    have cancel (z x y : ℝ) (nz : z≠0) : z*x=z*y ↔ x=y := mul_right_inj' nz
    have pr0 := (zero_lt_one.trans pr).ne'; have ps0 := (zero_lt_one.trans ps).ne'
    have pt0 := (zero_lt_one.trans pt).ne'
    have h0 : (b*e=c*d) ↔ u=s := by
      convert cancel (b*d) u (s) (by exact mul_ne_zero pb.ne' pd.ne') using 2 <;> dsimp
          [e,d,c,b] <;> ring
    have h1 : (a*e=c*d) ↔ u=r*s := by
      convert cancel (a*d) u (r*s) (by exact mul_ne_zero pa.ne' pd.ne') using 2 <;> dsimp
          [e,d,c,b] <;> ring
    have h2 : (a*e=b*d) ↔ u=r := by
      convert cancel (a*d) u (r) (by exact mul_ne_zero pa.ne' pd.ne') using 2 <;> dsimp
          [e,d,c,b] <;> ring
    have h3 : (a*e=b*c) ↔ (t*u)=r := by
      convert cancel (a*c) (t*u) (r) (by exact mul_ne_zero pa.ne' pc.ne') using 2 <;> dsimp
          [e,d,c,b] <;> ring
    have h4 : (a*d=b*c) ↔ t=r := by
      convert cancel (a*c) t (r) (by exact mul_ne_zero pa.ne' pc.ne') using 2 <;> dsimp
          [e,d,c,b] <;> ring
    simp only [h0,h1,h2,h3,h4]
  have rs : r<r*s := lt_mul_of_one_lt_right (zero_lt_one.trans pr) ps
  have sr : s<r*s := lt_mul_of_one_lt_left (zero_lt_one.trans ps) pr
  have ut : u<t*u := lt_mul_of_one_lt_left (zero_lt_one.trans pu) pt
  have tt : t<t*u := lt_mul_of_one_lt_right (zero_lt_one.trans pt) pu
  dsimp only [k]; rw [eqs]; by_cases A : u=s <;> by_cases B : u=r*s <;> by_cases C : u=r <;>
    by_cases D : t*u=r <;> by_cases E : t=r <;>
    simp only [A,B,C,D,E] <;> norm_num <;> grind

end MathlibExt.Probability.FiveMassQuartetCollisionBlindness
