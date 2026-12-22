/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set MeasureTheory

/-- **Joint height thresholds of two local peaks separated by one valley.**
Take five independent unit-uniform readings, and look for strict peaks at the second and
fourth positions. For thresholds $0\le t\le u\le1$, their joint exceedance probability
is $2/15-u^3/3+u^5/5+(u^3-t^3)(1-u^2)/6$. The marginal exceedance probability at $t$ is
$(1-t^3)/3$. The two peak indicators have strictly positive covariance whenever the
larger threshold is below one, although the individual readings are independent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent unit-uniform observations).
Proved here: the two-threshold peak kernel and the sign of the induced covariance.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem separated_peak_height_kernel (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) :
    let H := fun (z h : ℝ) => ∫ x in max z h..1,x
    let p := fun h : ℝ => (1-h^3)/3
    let j := ∫ z in (0:ℝ)..1,H z t*H z u
    (∫ z in (0:ℝ)..1,H z t)=p t ∧
      j=2/15-u^3/3+u^5/5+(u^3-t^3)*(1-u^2)/6 ∧
      j-p t*p u=(1-u)^3*(1+3*u+6*u^2+5*u^3)/45+
        (u^3-t^3)*(1-u)^2*(1+2*u)/18 ∧ (0<j-p t*p u ↔ u<1) := by
  intro H p j; have up := ht.trans htu
  have kernel z h : H z h=(1-(max z h)^2)/2 := by dsimp only [H]; rw [integral_id]; ring
  let P := fun z : ℝ => (1-z^2)/2
  have prim a b : (∫ z in a..b,P z)=(b-a)/2-(b^3-a^3)/6 := by
    have row z : P z=(1/2:ℝ)-(1/2)*z^2 := by dsimp only [P]; ring
    simp_rw [row]; rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,integral_pow]; simp; ring
  have square a b : (∫ z in a..b,(P z)^2)=(b-a)/4-(b^3-a^3)/6+(b^5-a^5)/20 := by
    have row z : (P z)^2=((1/4:ℝ)-(1/2)*z^2)+(1/4)*z^4 := by dsimp only [P]; ring
    simp_rw [row]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp_rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
    simp; ring
  have con h : Continuous (fun z => H z h) := by simp_rw [kernel]; fun_prop
  have mulc : Continuous (fun z => H z t*H z u) := (con t).mul (con u)
  have a : (∫ z in (0:ℝ)..t,H z t)=t*P t := by
    rw [intervalIntegral.integral_congr (g:=fun _ => P t) ?_,intervalIntegral.integral_const]
    · simp
    · intro z hz; rw [uIcc_of_le ht] at hz; simp only [kernel,max_eq_right hz.2,P]
  have b : (∫ z in t..1,H z t)=(1-t)/2-(1-t^3)/6 := by
    rw [intervalIntegral.integral_congr (g:=P) ?_,prim]
    · norm_num
    · intro z hz; rw [uIcc_of_le (htu.trans hu)] at hz; simp only [kernel,max_eq_left hz.1,P]
  have one : (∫ z in (0:ℝ)..1,H z t)=p t := by
    rw [←intervalIntegral.integral_add_adjacent_intervals ((con t).intervalIntegrable 0 t)
      ((con t).intervalIntegrable t 1),a,b]; dsimp only [P,p]; ring
  have l : (∫ z in (0:ℝ)..t,H z t*H z u)=t*(P t*P u) := by
    rw [intervalIntegral.integral_congr (g:=fun _ => P t*P u) ?_,intervalIntegral.integral_const]
    · simp
    · intro z hz; rw [uIcc_of_le ht] at hz
      simp only [kernel,max_eq_right hz.2,max_eq_right (hz.2.trans htu),P]
  have mid : (∫ z in t..u,H z t*H z u)=((u-t)/2-(u^3-t^3)/6)*P u := by
    rw [intervalIntegral.integral_congr (g:=fun z => P z*P u) ?_,
      intervalIntegral.integral_mul_const,prim]
    intro z hz; rw [uIcc_of_le htu] at hz; simp only [kernel,max_eq_left hz.1,max_eq_right hz.2,P]
  have r : (∫ z in u..1,H z t*H z u)=(1-u)/4-(1-u^3)/6+(1-u^5)/20 := by
    rw [intervalIntegral.integral_congr (g:=fun z => (P z)^2) ?_,square]
    · norm_num
    · intro z hz; rw [uIcc_of_le hu] at hz
      simp only [kernel,max_eq_left (htu.trans hz.1),max_eq_left hz.1,P,pow_two]
  have joint : j=2/15-u^3/3+u^5/5+(u^3-t^3)*(1-u^2)/6 := by
    dsimp only [j]
    rw [←intervalIntegral.integral_add_adjacent_intervals (mulc.intervalIntegrable 0 u)
      (mulc.intervalIntegrable u 1),←intervalIntegral.integral_add_adjacent_intervals
      (mulc.intervalIntegrable 0 t) (mulc.intervalIntegrable t u),l,mid,r]; dsimp only [P]; ring
  have cov : j-p t*p u=(1-u)^3*(1+3*u+6*u^2+5*u^3)/45+
      (u^3-t^3)*(1-u)^2*(1+2*u)/18 := by rw [joint]; dsimp only [p]; ring
  refine ⟨one,joint,cov,⟨?_,?_⟩⟩
  · intro z; exact lt_of_le_of_ne hu (by rintro rfl; rw [cov] at z; norm_num at z)
  · intro lim; rw [cov]; have a := sub_pos.mpr lim
    have b := sub_nonneg.mpr (pow_le_pow_left₀ ht htu 3); positivity

end InformationTheory
