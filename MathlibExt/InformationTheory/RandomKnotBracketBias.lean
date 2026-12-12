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

/-- **Midpoint bias and coupled bracket gaps from uniform calibration knots.**
Bracket a fixed $x\in[0,1]$ using $n$ independent unit-uniform knots and the two boundaries.
Let $L,R$ denote the distances to the two ends of the bracket. Their joint survivor at
admissible distances $u,v$ is $(1-u-v)^n$, since all knots must miss the same interval.
The midpoint has mean error $((1-x)^{n+1}-x^{n+1})/(2(n+1))$: its bias points inward and
vanishes exactly at one half. The joint moment is
$[1-x^{n+2}-(1-x)^{n+2}]/((n+1)(n+2))$, and the two gaps have nonpositive covariance.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent unit-uniform observations).
Proved here: the pointwise bracket bias, mixed moment and negative dependence bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_knot_bracket_bias (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) :
    let L := ∫ u in (0:ℝ)..x,(1-u)^n
    let R := ∫ v in (0:ℝ)..(1-x),(1-v)^n
    let J := ∫ u in (0:ℝ)..x,∫ v in (0:ℝ)..(1-x),(1-u-v)^n
    (R-L)/2=((1-x)^(n+1)-x^(n+1))/(2*(n+1:ℝ)) ∧
      ((R-L)/2=0 ↔ x=1/2) ∧
      J=(1-x^(n+2)-(1-x)^(n+2))/((n+1:ℝ)*(n+2:ℝ)) ∧ J≤L*R := by
  intro L R J; have xp := hx.1; have yp := sub_nonneg.mpr hx.2
  have tail (a b : ℝ) (k : ℕ) : (∫ v in (0:ℝ)..b,(a-v)^k)=
      (a^(k+1)-(a-b)^(k+1))/(k+1:ℝ) := by
    rw [intervalIntegral.integral_comp_sub_left (fun v : ℝ => v^k) a,sub_zero,integral_pow]
  have n1 : 0<(n+1:ℝ) := by positivity
  have n2 : 0<(n+2:ℝ) := by positivity
  have leq : L=(1-(1-x)^(n+1))/(n+1:ℝ) := by dsimp only [L]; rw [tail,one_pow]
  have req : R=(1-x^(n+1))/(n+1:ℝ) := by dsimp only [R]; rw [tail,one_pow]; congr 3; ring
  have bias : (R-L)/2=((1-x)^(n+1)-x^(n+1))/(2*(n+1:ℝ)) := by rw [leq,req]; field_simp; ring
  refine ⟨bias,⟨?_,?_⟩,?_,?_⟩
  · rw [bias]; intro h
    have z := (div_eq_zero_iff.mp h).resolve_right (mul_pos (by norm_num) n1).ne'
    have e := (pow_left_inj₀ yp xp (by omega : n+1≠0)).mp (sub_eq_zero.mp z); linarith only [e]
  · intro e; rw [bias,e,show (1:ℝ)-1/2=1/2 by norm_num,sub_self,zero_div]
  · have inner u : (∫ v in (0:ℝ)..(1-x),(1-u-v)^n)=
        ((1-u)^(n+1)-(x-u)^(n+1))/(n+1:ℝ) := by rw [tail]; congr 3; ring
    dsimp only [J]; simp_rw [inner]; rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      tail,tail,one_pow,sub_self,zero_pow (by omega : n+1+1≠0),sub_zero]
    push_cast; rw [show (n:ℝ)+1+1=n+2 by ring]; field_simp; ring
  · have inner u (hu : u∈Icc 0 x) : (∫ v in (0:ℝ)..(1-x),(1-u-v)^n)≤(1-u)^n*R := by
      dsimp only [R]; rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on yp
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro v hv; rw [←mul_pow]; apply pow_le_pow_left₀ (by linarith only [hu.2,hv.2])
      nlinarith only [mul_nonneg hu.1 hv.1]
    dsimp only [J,L]; rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on xp
      (by simp_rw [tail]; apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) inner

end InformationTheory
