/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory Set

/-- **An extending dead time aliases the whole observed-gap transform.**
Independent exponential gaps have rate $r>0$. An arrival is recorded only if the gap before
it exceeds $d$; every arrival restarts the blind interval, even when not recorded. The next
recorded gap sums the short gaps and the final long one. At $s>0$ its Laplace transform is
$y e^{-sd}/(s+y e^{-sd})$, where $y=r e^{-rd}$. One transform evaluation identifies $y$
but no number of evaluations at this dead time can distinguish rates sharing $y$. Recorded
rates at two different dead times identify the actual input rate by their log ratio.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330 (exponential waiting-time densities).
Proved here: the extending-counter transform, its aliasing, and two-dead-time inversion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem extending_deadtime_gap_law (r d s : ℝ) (hr : 0 < r) (hd : 0 ≤ d) (hs : 0 < s) :
    let y := fun a t : ℝ => a*exp (-a*t)
    let F := fun a t z : ℝ => y a t*exp (-z*t)/(z+y a t*exp (-z*t))
    let f := fun x : ℝ => r*exp (-(r+s)*x)
    let A := ∫ x in (0:ℝ)..d,f x
    let B := ∫ x : ℝ in Ioi d,f x
    HasSum (fun k : ℕ => A^k*B) (F r d s) ∧
      y r d=s*exp (s*d)*F r d s/(1-F r d s) ∧
      (∀ a>0, (F a d s=F r d s ↔ y a d=y r d)) ∧
      ∀ t : ℝ,t≠d → log (y r d/y r t)/(t-d)=r := by
  intro y F f A B; have rs := add_pos hr hs
  let z := exp (-(r+s)*d); have zp : 0<z := exp_pos _
  have zl : z≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rs.le) hd)
  have b : B=r*z/(r+s) := by
    dsimp only [B,f]
    rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr rs)]
    change r*(-z/(-(r+s)))=r*z/(r+s); rw [neg_div_neg_eq]; ring
  have a : A=r*(1-z)/(r+s) := by
    dsimp only [A,f]; rw [intervalIntegral.integral_const_mul]
    have der x : HasDerivAt (fun u => exp (-(r+s)*u)/(-(r+s))) (exp (-(r+s)*x)) x := by
      have h := (((hasDerivAt_id x).const_mul (-(r+s))).exp).div_const (-(r+s))
      convert h using 1 <;> dsimp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    change r*(z/(-(r+s))-exp (-(r+s)*0)/(-(r+s)))=r*(1-z)/(r+s)
    rw [mul_zero,exp_zero,div_neg,div_neg]; ring
  have an : 0≤A := a ▸ div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr zl)) rs.le
  have al : A<1 := by rw [a,div_lt_one rs]; nlinarith only [mul_pos hr zp,hs]
  have g : y r d*exp (-s*d)=r*z := by dsimp only [y,z]; rw [mul_assoc,←exp_add]; congr 2; ring
  refine ⟨?_,?_,?_,?_⟩
  · convert (hasSum_geometric_of_lt_one an al).mul_right B using 1
    dsimp only [F]; rw [g,a,b]; have den : 1-r*(1-z)/(r+s)=(s+r*z)/(r+s) := by field_simp; ring
    rw [den]; field_simp
  · let u := y r d*exp (-s*d); have up : 0<u := by dsimp [u,y]; positivity
    change y r d=s*exp (s*d)*(u/(s+u))/(1-u/(s+u))
    rw [show 1-u/(s+u)=s/(s+u) by field_simp; ring]; field_simp
    dsimp only [u]; rw [show -s*d= -(s*d) by ring,exp_neg]; field_simp
  · intro b hb; dsimp only [F]; have rp : 0<y r d := mul_pos hr (exp_pos _)
    have bp : 0<y b d := mul_pos hb (exp_pos _)
    constructor
    · intro h; have cross := (div_eq_div_iff (by positivity) (by positivity)).mp h
      have z : (y b d-y r d)*(s*exp (-s*d))=0 := by linear_combination cross
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (mul_pos hs (exp_pos _)).ne')
    · intro h; rw [h]
  · intro t ne; dsimp only [y]; rw [mul_div_mul_left _ _ hr.ne',←exp_sub,log_exp]
    field_simp [sub_ne_zero.mpr ne]; ring

end InformationTheory
