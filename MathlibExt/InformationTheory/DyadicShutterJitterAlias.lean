/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **Two dyadic harmonic ratios of a jittered rectangular aperture leave at most two fits.**
An aperture has angular half-width $0<t<\pi/2$. Its ideal harmonic magnitudes are
proportional to $|\sin(jt)|/j$. Gaussian phase jitter multiplies amplitude by a factor
of the form $e^{-s j^2/2}$, with $s\ge0$. Write $D=e^{-3s}$, let $x>0$ be the squared
second-to-first amplitude ratio, and let $y$ be the fourth-to-second amplitude ratio.
A fit requires $y\ge0$ and $\cos^2t=x/D$. The possible $D$ are $x+\sqrt{x^2+y}$ and,
only when $y<x^2$, $x+\sqrt{x^2-y}$; discard any value above one. At $y=0$ the branches
coincide. No common amplitude scale is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.8, p. 176, asks about Gaussian divergence. Proved here: the
two-branch fit for jitter and angular width from dyadically spaced harmonic ratios.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dyadic_shutter_jitter_alias (x y D t : ℝ) (xp : 0 < x) (ang : t ∈ Ioo 0 (π / 2)) :
    (D∈Ioc (0:ℝ) 1 ∧ D*(sin (2*t)/(2*sin t))^2=x ∧
      D^2*|sin (4*t)/(2*sin (2*t))|=y) ↔
      0≤y ∧ D≤1 ∧ (cos t)^2=x/D ∧
        (D=x+sqrt (x^2+y) ∨ (y<x^2 ∧ D=x+sqrt (x^2-y))) := by
  have sp := sin_pos_of_pos_of_lt_pi ang.1 (by linarith only [ang.2,Real.pi_pos])
  have sp' := sin_pos_of_pos_of_lt_pi (by linarith only [ang.1] : 0<2*t) (by linarith only [ang.2])
  have ct := cos_pos_of_mem_Ioo ⟨by linarith only [ang.1,Real.pi_pos],ang.2⟩
  have c1 : cos t<1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith only [ang.2,Real.pi_pos]) ang.1
  have cs : (cos t)^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr c1) (by linarith only [ct] : 0<1+cos t)]
  rw [show sin (2*t)/(2*sin t)=cos t by rw [sin_two_mul]; field_simp]
  have four : sin (4*t)/(2*sin (2*t))=2*(cos t)^2-1 := by
    rw [show 4*t=2*(2*t) by ring,sin_two_mul]; field_simp; rw [cos_two_mul]
  rw [four]
  have absEq (dp : 0<D) (e : (cos t)^2=x/D) : D^2*|2*(cos t)^2-1|=|(D-x)^2-x^2| := by
    rw [←abs_of_nonneg (sq_nonneg D),←abs_mul,←abs_neg]; congr 1; rw [e]; field_simp; ring
  constructor
  · rintro ⟨di,one,two⟩
    have e : (cos t)^2=x/D := (eq_div_iff di.1.ne').mpr (by linarith only [one])
    have dx : 0<D-x := by nlinarith only [one,mul_pos di.1 (sub_pos.mpr cs)]
    rw [absEq di.1 e] at two; refine ⟨two ▸ abs_nonneg _,di.2,e,?_⟩
    rcases le_total 0 ((D-x)^2-x^2) with h|h
    · left; rw [abs_of_nonneg h] at two; have z : x^2+y=(D-x)^2 := by linarith only [two]
      rw [z,sqrt_sq dx.le]; ring
    · right; rw [abs_of_nonpos h] at two; have z : x^2-y=(D-x)^2 := by linarith only [two]
      exact ⟨by nlinarith only [z,sq_pos_of_pos dx],by rw [z,sqrt_sq dx.le]; ring⟩
  · rintro ⟨yn,du,e,branch⟩
    have root : 0<D ∧ |(D-x)^2-x^2|=y := by
      rcases branch with rfl|⟨hy,rfl⟩
      · refine ⟨by positivity,?_⟩
        rw [add_sub_cancel_left,sq_sqrt (by positivity),add_sub_cancel_left,abs_of_nonneg yn]
      · refine ⟨by positivity,?_⟩
        rw [add_sub_cancel_left,sq_sqrt (sub_nonneg.mpr hy.le),sub_sub_cancel_left,abs_neg,
          abs_of_nonneg yn]
    refine ⟨⟨root.1,du⟩,?_,(absEq root.1 e).trans root.2⟩; rw [e]; field_simp [root.1.ne']

end InformationTheory
