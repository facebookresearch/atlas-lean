/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real Set MeasureTheory

/-- **Mean series and parallel strengths identify two unknown uniform strength limits.**
Independent strengths are uniform from zero to limits $a,b$ with $0<b\le a$. The series
system withstands stress up to the smaller strength, the parallel system up to the larger.
Write $m,M$ for their respective means. Their sum gives $T=a+b=2(m+M)$, while
$H=T-6m=(a-b)^2/a$. Hence the difference in limits is
$(H+\sqrt{H^2+8HT})/4$. In particular $M\ge2m$, with equality exactly for equal limits.
Series strength alone would confound the two parameters.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform observations).
Proved here: the stress-survival integrals and inversion of their two means.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_pair_stress_inverse (a b : ℝ) (hb : 0 < b) (order : b ≤ a) :
    let f := fun x : ℝ => 1-x/a; let g := fun x : ℝ => 1-x/b
    let m := ∫ x in (0:ℝ)..b,f x*g x
    let M := (∫ x in (0:ℝ)..b,f x+g x-f x*g x)+(∫ x in b..a,f x)
    let T := 2*(m+M); let H := T-6*m; let d := (H+sqrt (H^2+8*H*T))/4
    m=b/2-b^2/(6*a) ∧ M=a/2+b^2/(6*a) ∧ H=(a-b)^2/a ∧
      a=(T+d)/2 ∧ b=(T-d)/2 ∧ 2*m≤M ∧ (M=2*m ↔ a=b) := by
  intro f g m M T H d; have ha := hb.trans_le order
  have poly (z k l c : ℝ) : (∫ x in (0:ℝ)..z,c+k*x+l*x^2)=c*z+k*z^2/2+l*z^3/3 := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
    rw [intervalIntegral.integral_const_mul,integral_id]; simp; ring
  have small : m=b/2-b^2/(6*a) := by
    dsimp only [m]; have row x : f x*g x=1+(-(1/a+1/b))*x+(1/(a*b))*x^2 := by dsimp [f,g]; ring
    simp_rw [row,poly]; field_simp; ring
  have piece : (∫ x in b..a,f x)=(a-b)-(a^2-b^2)/(2*a) := by
    have row x : f x=1+(-1/a)*x := by dsimp only [f]; ring
    simp_rw [row]; rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,integral_id]; simp; ring
  have large : M=a/2+b^2/(6*a) := by
    dsimp only [M]; have row x : f x+g x-f x*g x=1+0*x+(-1/(a*b))*x^2 := by dsimp [f,g]; ring
    simp_rw [row,poly,piece]; field_simp; ring
  have total : T=a+b := by dsimp only [T]; rw [small,large]; ring
  have id : H=(a-b)^2/a := by dsimp only [H]; rw [total,small]; field_simp; ring
  have prod : H*a=(a-b)^2 := (eq_div_iff ha.ne').mp id
  have down : H≤a-b := by
    rw [id,div_le_iff₀ ha]; nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr order)]
  have rt : sqrt (H^2+8*H*T)=4*(a-b)-H := by
    have hn : 0≤H := id ▸ div_nonneg (sq_nonneg _) ha.le
    have tn : 0<T := total ▸ add_pos ha hb
    have z := sq_sqrt (show 0≤H^2+8*H*T by positivity)
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by linarith only [order,down])).mp
    rw [z,total]; linear_combination 16*prod
  have gap : d=a-b := by dsimp only [d]; rw [rt]; ring
  have positive : 0≤H := id ▸ div_nonneg (sq_nonneg _) ha.le
  have eq : M=2*m ↔ a=b := by
    constructor
    · intro e; have z : H=0 := by dsimp only [H,T]; rw [e]; ring
      rw [z,zero_mul] at prod; exact sub_eq_zero.mp (sq_eq_zero_iff.mp prod.symm)
    · intro e; rw [e,sub_self,zero_pow (by decide),zero_div] at id
      dsimp only [H,T] at id; linarith only [id]
  refine ⟨small,large,id,by rw [total,gap]; ring,by rw [total,gap]; ring,?_,eq⟩
  dsimp only [H,T] at positive; linarith only [positive]

end InformationTheory
