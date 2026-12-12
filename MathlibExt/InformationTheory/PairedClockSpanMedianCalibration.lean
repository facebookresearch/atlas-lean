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
open Real Set MeasureTheory

/-- **Two round-trip span medians separate a directional delay skew from an instrument shift.**
Condition independent exponential forward and reverse delays on their positive sum $w$. The
forward share in time units has density proportional to $e^{kt}$ on $[0,w]$, where $k$ is
the reverse rate minus the forward rate. Report its median plus an unknown common offset.
For two spans $0<u<v$ the readings $x,y$ determine the signed rate difference and the offset
uniquely exactly when $0<y-x<v-u$. Equal rates are allowed: in that case the span median is
its midpoint. The assertion identifies the difference of the rates, not their common level.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.6(a), p. 330, poses testing with exponential observations.
Proved here: the two-span feasibility and uniqueness criterion for shifted median reports.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_clock_span_median_calibration (u v x y : ℝ) (up : 0 < u) (uv : u < v) :
    let M := fun k w : ℝ => if k=0 then w/2 else log ((1+exp (k*w))/2)/k
    (∃! z : ℝ × ℝ,z.2+M z.1 u=x ∧ z.2+M z.1 v=y) ↔ 0<y-x ∧ y-x<v-u := by
  intro M; let S := fun z : ℝ => exp z/(1+exp z)
  let D := fun k : ℝ => ∫ t in u..v,S (k*t)
  have pos z : 0<S z := by dsimp only [S]; positivity
  have less z : S z<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have inc : StrictMono S := by
    intro i j h; dsimp only [S]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [exp_lt_exp.mpr h]
  have cont k : Continuous (fun t => S (k*t)) := by
    dsimp only [S]; fun_prop (disch := intro z; positivity)
  have primitive k : D k=M k v-M k u := by
    by_cases kz : k=0
    · subst k; simp [D,M,S,intervalIntegral.integral_const]; ring
    have der t : HasDerivAt (M k) (S (k*t)) t := by
      have e : HasDerivAt (fun w : ℝ => exp (k*w)) (exp (k*t)*k) t := by
        convert (((hasDerivAt_id t).const_mul k).exp) using 1 <;> simp
      have f := ((((e.const_add 1).div_const 2).log (by positivity)).div_const k)
      simp only [M,ite_eq_right kz]; convert f using 1; dsimp only [S]; field_simp
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t)
      ((cont k).intervalIntegrable _ _)
  have mono : StrictMono D := by
    intro i j ij; apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt uv
      (cont i).continuousOn (cont j).continuousOn
    · intro t ht; exact (inc (mul_lt_mul_of_pos_right ij (up.trans ht.1))).le
    · exact ⟨u,⟨le_rfl,uv.le⟩,inc (mul_lt_mul_of_pos_right ij up)⟩
  have bounds k : 0<D k ∧ D k<v-u := by
    have l := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt uv
      (continuousOn_const (c:=(0:ℝ))) (cont k).continuousOn (fun t _ => (pos _).le)
      ⟨u,⟨le_rfl,uv.le⟩,pos _⟩
    have r := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt uv
      (cont k).continuousOn (continuousOn_const (c:=(1:ℝ))) (fun t _ => (less _).le)
      ⟨u,⟨le_rfl,uv.le⟩,less _⟩
    exact ⟨by simpa only [intervalIntegral.integral_zero] using l,
      by simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using r⟩
  constructor
  · rintro ⟨⟨k,c⟩,⟨e,f⟩,_⟩; dsimp only at e f
    have h := bounds k; rw [primitive] at h; constructor <;> linarith only [h.1,h.2,e,f]
  · rintro ⟨lo,hi⟩; let r := (y-x)/(v-u); have span := sub_pos.mpr uv
    have rp : 0<r := div_pos lo span; have ru : r<1 := (div_lt_one span).mpr hi
    let z := log (r/(1-r)); have sz : S z=r := by
      dsimp only [S,z]; rw [exp_log (div_pos rp (sub_pos.mpr ru))]; field_simp; ring
    let A := min 0 (z/u); let B := max 0 (z/u)
    have low t (ht : u≤t) : S (A*t)≤r := by
      rw [←sz]; apply inc.monotone; calc
        A*t ≤ A*u := mul_le_mul_of_nonpos_left ht (min_le_left _ _)
        _ ≤ (z/u)*u := mul_le_mul_of_nonneg_right (min_le_right _ _) up.le
        _ = z := div_mul_cancel₀ _ up.ne'
    have high t (ht : u≤t) : r≤S (B*t) := by
      rw [←sz]; apply inc.monotone; calc
        z = (z/u)*u := (div_mul_cancel₀ _ up.ne').symm
        _ ≤ B*u := mul_le_mul_of_nonneg_right (le_max_right _ _) up.le
        _ ≤ B*t := mul_le_mul_of_nonneg_left ht (le_max_left _ _)
    have L := intervalIntegral.integral_mono_on (μ:=volume) uv.le ((cont A).intervalIntegrable _ _)
      (intervalIntegrable_const (c:=r)) (fun t ht => low t ht.1)
    have H := intervalIntegral.integral_mono_on (μ:=volume) uv.le (intervalIntegrable_const (c:=r))
      ((cont B).intervalIntegrable _ _) (fun t ht => high t ht.1)
    have total : (v-u)*r=y-x := by dsimp only [r]; field_simp
    rw [intervalIntegral.integral_const,smul_eq_mul,total] at L H
    have cd : Continuous D := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun k t : ℝ => S (k*t)) (by dsimp [Function.uncurry,S]; fun_prop
        (disch := intro z; positivity)) continuous_const
    obtain ⟨k,_,e⟩ := intermediate_value_Icc (a:=A) (b:=B)
      ((min_le_left _ _).trans (le_max_left _ _)) cd.continuousOn ⟨L,H⟩
    have f := primitive k; refine ⟨(k,x-M k u),⟨by dsimp; ring,by dsimp; linarith only [e,f]⟩,?_⟩
    rintro ⟨K,c⟩ ⟨h₁,h₂⟩; dsimp only at h₁ h₂; have g := primitive K
    have kk : K=k := mono.injective (by linarith only [g,h₁,h₂,e]); subst K
    exact Prod.ext rfl (by dsimp; linarith only [h₁])

end InformationTheory
