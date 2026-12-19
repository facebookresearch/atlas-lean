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
open Real MeasureTheory Set

/-- **Wrong-winner frequency and retest optimism separate a location gap and uniform noise.**
Two arms have true means separated by $d\ge0$ and independent selection errors uniform on
$[-s,s]$, $s>0$. Select the higher reading, then obtain an independent unbiased repeat on
that arm. Suppose the lower arm is selected with positive probability $p$, with either arm
labeled lower in a tie of true means. Let $b>0$ be the mean drop from the selected reading
to its repeat. Compatibility requires and suffices that $p\le1/2$. The normalized gap is
$q=2-\sqrt{8p}$, the noise half-width is $3b/[2p(1+q)]$, and the gap is $sq$. The singular
case of no wrong winners is excluded.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a tail question for independent uniform
draws. Proved here: the two-arm selection and repeat-measurement inverse from two summaries.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_arm_retest_optimism_inverse (p b : ℝ) (pp : 0 < p) (bp : 0 < b) :
    let W := fun x : ℝ => ∫ u in x..2,(2-u)/4
    let B := fun s x : ℝ => s*∫ u in x..2,u*(2-u)/4
    let q := 2-sqrt (8*p); let S := 3*b/(2*p*(1+q)); let D := S*q
    ∀ s d : ℝ,0<s ∧ 0≤d ∧ d<2*s ∧ W (d/s)=p ∧ B s (d/s)=b ↔ p≤1/2 ∧ s=S ∧ d=D := by
  intro W B q S D
  have ww x : W x=(2-x)^2/8 := by
    dsimp only [W]; simp_rw [div_eq_mul_inv]; rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous (fun u : ℝ => u)).intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const]; simp; ring
  have bb s x : B s x=s*W x*(2*(1+x)/3) := by
    dsimp only [B]; simp_rw [show ∀ u : ℝ,u*(2-u)/4=(2*u-u^2)*(1/4) by intro u; ring]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun u : ℝ => 2*u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ => u^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,integral_id,integral_pow,ww]; norm_num; ring
  intro s d; constructor
  · rintro ⟨sp,dn,du,eq,eb⟩; let x := d/s; have xn : 0≤x := div_nonneg dn sp.le
    have xu : x<2 := (div_lt_iff₀ sp).mpr du
    change W x=p at eq; change B s x=b at eb
    have z : 8*p=(2-x)^2 := by rw [ww] at eq; linarith only [eq]
    have h : q=x := by dsimp only [q]; rw [z,sqrt_sq (sub_nonneg.mpr xu.le)]; ring
    have valid : p≤1/2 := by nlinarith only [z,mul_nonneg xn (show 0≤4-x by linarith only [xu])]
    have se : s=S := by
      dsimp only [S]; rw [h]; apply (eq_div_iff (by positivity)).mpr
      rw [bb,eq] at eb; linarith only [eb]
    exact ⟨valid,se,by dsimp only [D]; rw [←se,h]; dsimp only [x]; field_simp⟩
  · rintro ⟨bound,rfl,rfl⟩; have rad := mul_pos (by norm_num : (0:ℝ)<8) pp
    have sq := sq_sqrt rad.le; have rt := sqrt_pos.mpr rad
    have qn : 0≤q := by dsimp only [q]; nlinarith only [sq,rt,bound,sq_nonneg (sqrt (8*p)-2)]
    have qu : q<2 := by dsimp only [q]; linarith only [rt]
    have sp : 0<S := div_pos (mul_pos (by norm_num) bp) (by positivity)
    have eq : W q=p := by rw [ww]; dsimp only [q]; rw [sub_sub_cancel,sq]; ring
    have d : D/S=q := by dsimp only [D]; field_simp
    refine ⟨sp,mul_nonneg sp.le qn,
      by dsimp only [D]; nlinarith only [mul_pos sp (sub_pos.mpr qu)],?_,?_⟩
    · rw [d,eq]
    · rw [d,bb,eq]; dsimp only [S]; field_simp

end InformationTheory
