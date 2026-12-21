/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory
open Real Finset MeasureTheory intervalIntegral

/-- **Winner-only Fisher information in a censored race, and an explicit comparison integral.**
For independent exponential clocks let $w_i$ be their positive normalized rates and $z>0$
the deadline in total-rate units. Perturb the rates with fractional slopes $u_i$, and let
$m=\sum_i w_i u_i$. Record the winning label or a timeout, with the outcome masses given
explicitly. Its directional Fisher information is
$(1-e^{-z})\sum_i w_i(u_i-m)^2+z^2m^2/(e^z-1)$. The explicit quantity
$e^{-z}(zm)^2+\int_0^z e^{-x}\sum_i w_i(u_i-xm)^2\,dx$ equals $(1-e^{-z})\sum_i w_i u_i^2$,
and it equals the winner-only information when $m=0$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6.2, pp. 38–39 (Fisher information of parametric models).
Proved here: the winner-only information formula and the value of the comparison integral.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem censored_race_information {I : Type*} [Fintype I] (w u : I → ℝ) (z : ℝ)
    (hz : 0 < z) (hw : ∀ i, 0 < w i) (mass : ∑ i, w i = 1) :
    let m := ∑ i,w i*u i
    let s := 1-exp (-z)
    let none := fun t : ℝ => exp (-z*(1+t*m))
    let win := fun i (t : ℝ) => (1-none t)*(w i*(1+t*u i))/(1+t*m)
    let J := (deriv none 0)^2/none 0+∑ i,(deriv (win i) 0)^2/(win i 0)
    let full := exp (-z)*(z*m)^2+∫ x in (0:ℝ)..z,exp (-x)*(∑ i,w i*(u i-x*m)^2)
    J = s*(∑ i,w i*(u i-m)^2)+z^2*m^2/(exp z-1) ∧
      full=s*(∑ i,w i*(u i)^2) ∧ (m=0 → full=J) := by
  intro m s none win J full
  let e := exp (-z)
  have ep : 0<e := exp_pos _; have sp : 0<s := sub_pos.mpr ((exp_lt_one_iff).mpr (by linarith))
  have n₀ : none 0=e := by simp [none,e]
  have dn : HasDerivAt none (-z*m*e) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).mul_const m).const_add 1).const_mul (-z)).exp) using 1 <;>
      simp [none,e]; ring
  have dw i : HasDerivAt (win i) (w i*(s*(u i-m)+z*m*e)) 0 := by
    convert (((dn.const_sub 1).mul
      ((((hasDerivAt_id (0:ℝ)).mul_const (u i)).const_add 1).const_mul (w i))).div
      (((hasDerivAt_id (0:ℝ)).mul_const m).const_add 1) (by norm_num)) using 1
    · funext t; rfl
    · simp [n₀,s,e]; ring
  let v := ∑ i,w i*(u i-m)^2
  have center : ∑ i,w i*(u i-m)=0 := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul]; exact sub_self _
  have vals (t b : ℝ) : (∑ i,w i*(t*(u i-m)+b)^2) = t^2*v+b^2 := by
    have pt i : w i*(t*(u i-m)+b)^2 = t^2*(w i*(u i-m)^2)+(2*t*b)*(w i*(u i-m))+b^2*w i := by ring
    simp_rw [pt,sum_add_distrib,←mul_sum,center,mass,mul_zero,add_zero,mul_one]; rfl
  have rep i : (deriv (win i) 0)^2/(win i 0) = (1/s)*(w i*(s*(u i-m)+z*m*e)^2) := by
    rw [(dw i).deriv]; have val : win i 0=s*w i := by dsimp only [win]; rw [n₀]; simp [s,e]
    rw [val]; field_simp [sp.ne',(hw i).ne']
  have je : J=s*v+z^2*m^2/(exp z-1) := by
    dsimp only [J]; simp_rw [rep,←mul_sum,vals]; rw [dn.deriv,n₀]
    have inv : exp z=1/e := by dsimp only [e]; rw [exp_neg]; field_simp
    have delta : exp z-1=(1-e)/e := by rw [inv]; field_simp [ep.ne']
    rw [delta,show s=1-e from rfl]; field_simp [ep.ne',(show 1-e≠0 from sp.ne')]; ring
  have form x : (∑ i,w i*(u i-x*m)^2)=v+(1-x)^2*m^2 := by
    have eq i : u i-x*m=1*(u i-m)+(1-x)*m := by ring
    simp_rw [eq]; rw [vals]; ring
  have int : (∫ x in (0:ℝ)..z,exp (-x)*(v+(1-x)^2*m^2)) =
      (-(v+(1+z^2)*m^2)*e)+(v+m^2) := by
    let F := fun x : ℝ => (-(v+(1+x^2)*m^2))*exp (-x)
    have dd x : HasDerivAt F (exp (-x)*(v+(1-x)^2*m^2)) x := by
      convert ((((((hasDerivAt_id x).pow 2).const_add 1).mul_const (m^2)).const_add v).neg.mul
        (hasDerivAt_id x).neg.exp) using 1
      · funext t; rfl
      · dsimp; ring
    have id := integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=z) (fun x _ => dd x)
      ((by fun_prop : Continuous fun x : ℝ => exp (-x)*(v+(1-x)^2*m^2)).intervalIntegrable ..)
    rw [id]; simp [F,e]; ring
  have moments : (∑ i,w i*(u i)^2)=v+m^2 := by
    have h := vals 1 m; simpa using h
  have fe : full=s*(∑ i,w i*(u i)^2) := by
    dsimp only [full]; simp_rw [form]; rw [int,moments]; dsimp [s,e]; ring
  exact ⟨je,fe,fun zero => by rw [fe,je,moments,zero]; ring⟩

end InformationTheory
