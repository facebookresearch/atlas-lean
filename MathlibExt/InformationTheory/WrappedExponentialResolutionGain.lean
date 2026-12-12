/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory

/-- **Information recovered by doubling the period of a wrapped exponential timer.**
Record an exponential waiting time modulo a fixed period. In units of the mean waiting
time let the period be $t>0$. Summing over possible whole turns gives the truncated
exponential phase density. The information in a reading about log rate is
$1-t^2e^{-t}/(1-e^{-t})^2$. Doubling the period recovers exactly
$t^2e^{-t}/(1+e^{-t})^2$ information, strictly positive at every finite positive period.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential rate models).
Proved here: information of a modulo-period reading and the exact gain at doubled resolution.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem wrapped_exponential_resolution_gain (t : ℝ) (ht : 0 < t) :
    let q := exp (-t)
    let I := fun s : ℝ => (∫ x in (0:ℝ)..s,exp (-x)*(1-x-s*exp (-s)/(1-exp (-s)))^2)/
      (1-exp (-s))
    (∀ x : ℝ,HasSum (fun n : ℕ => exp (-(x+n*t))) (exp (-x)/(1-q))) ∧
      (∀ y : ℝ,HasDerivAt (fun s : ℝ => log s-s*y-log (1-exp (-s)))
        ((1-t*y-t*q/(1-q))/t) t) ∧
      I t=1-t^2*q/(1-q)^2 ∧ I (2*t)-I t=t^2*q/(1+q)^2 ∧ I t<I (2*t) := by
  intro q I
  have qp : 0<q := exp_pos _; have qu : q<1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have info (s : ℝ) (sp : 0<s) : I s=1-s^2*exp (-s)/(1-exp (-s))^2 := by
    let v := exp (-s); have vu : v<1 := exp_lt_one_iff.mpr (neg_neg_of_pos sp)
    let a := 1-s*v/(1-v)
    let G := fun x : ℝ => -exp (-x)*((x-a)^2+2*(x-a)+2)
    have der x : HasDerivAt G (exp (-x)*(a-x)^2) x := by
      have e := ((hasDerivAt_id x).neg.exp).neg
      have p := (((hasDerivAt_id x).sub_const a).pow 2).add
        (((hasDerivAt_id x).sub_const a).const_mul 2)
      convert e.mul (p.add_const 2) using 1
      · rfl
      · simp; ring
    change (∫ x in (0:ℝ)..s,exp (-x)*(1-x-s*v/(1-v))^2)/(1-v)=1-s^2*v/(1-v)^2
    have row x : 1-x-s*v/(1-v)=a-x := by dsimp only [a]; ring
    simp_rw [row]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp only [G]; rw [neg_zero,exp_zero]; change (-v*_ - -1*_)/(1-v)=_
    dsimp only [a]; field_simp [(sub_pos.mpr vu).ne']; ring
  have double : exp (-(2*t))=q^2 := by
    dsimp only [q]; rw [show -(2*t)=(-t)+(-t) by ring,exp_add]; ring
  have gain : I (2*t)-I t=t^2*q/(1+q)^2 := by
    rw [info _ (by positivity),info _ ht,double]; change 1-(2*t)^2*q^2/(1-q^2)^2-(1-t^2*q/(1-q)^2)=_
    rw [show 1-q^2=(1-q)*(1+q) by ring]; field_simp [(sub_pos.mpr qu).ne']; ring
  refine ⟨?_,?_,info _ ht,gain,sub_pos.mp (gain ▸ (by positivity))⟩
  · intro x; have h := (hasSum_geometric_of_lt_one qp.le qu).mul_left (exp (-x))
    convert h using 1
    · funext n; rw [show -(x+n*t)= -x+n*(-t) by ring,exp_add,exp_nat_mul]
    · rw [div_eq_mul_inv]
  · intro y; have e := (hasDerivAt_id t).neg.exp
    have h := (((hasDerivAt_log ht.ne').sub ((hasDerivAt_id t).mul_const y))).sub
      ((e.const_sub 1).log (sub_pos.mpr qu).ne')
    convert h using 1
    · rfl
    · simp; dsimp only [q]; field_simp [ht.ne',(sub_pos.mpr qu).ne']

end InformationTheory
