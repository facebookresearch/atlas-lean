/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Two contour pairs with doubled leading time identify a rectangular pulse's decay.**
Filter a rectangular pulse of unknown duration $d$ through a first-order response of rate
$r>0$. Up to an unknown positive amplitude, its rising edge is $1-e^{-rt}$ and its trailing
edge is $(e^{rd}-1)e^{-rt}$. For $s>0$, match the level at time $s$ with a trailing reading
at $u$, and the level at $2s$ with one at $v<u$. Assume $2s\le d\le v$. The four crossing
times determine both rate and pulse duration without the values of either contour. A different
positive gain does not affect the calibration.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation for a linear dynamical system.
Proved here: identification from two matched contours of a finite-width relaxation pulse.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem matched_pulse_contour_rate (s u v r d R D : ℝ) (sp : 0 < s) (vu : v < u)
    (rp : 0 < r) (Rp : 0 < R) :
    let fit := fun a b : ℝ => 2*s≤b ∧ b≤v ∧
      1-exp (-a*s)=(exp (a*b)-1)*exp (-a*u) ∧
      1-exp (-a*(2*s))=(exp (a*b)-1)*exp (-a*v)
    fit r d → fit R D → r=R ∧ d=D := by
  intro fit low high
  have key a b (ap : 0<a) (f : fit a b) : exp (a*(u-v))=1+exp (-a*s) := by
    obtain ⟨_,_,h,k⟩ := f
    have square : exp (-a*(2*s))=exp (-a*s)^2 := by
      rw [←exp_nat_mul]; congr 1; ring
    have move : exp (a*(u-v))*exp (-a*u)=exp (-a*v) := by rw [←exp_add]; congr 1; ring
    have den : 0<1-exp (-a*s) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ap) sp))
    apply (mul_right_cancel₀ den.ne'); calc
      exp (a*(u-v))*(1-exp (-a*s)) = (exp (a*b)-1)*exp (-a*v) := by rw [h,←move]; ring
      _ = (1+exp (-a*s))*(1-exp (-a*s)) := by rw [←k,square]; ring
  have unique a A b B (ap : 0<a) (Ap : 0<A) (f : fit a b) (g : fit A B) : ¬a<A := by
    intro lt; have e := exp_lt_exp.mpr (mul_lt_mul_of_pos_right lt (sub_pos.mpr vu))
    rw [key _ _ ap f,key _ _ Ap g] at e
    have z := exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg lt) sp); linarith only [e,z]
  have eq := le_antisymm (le_of_not_gt (unique _ _ _ _ Rp rp high low))
    (le_of_not_gt (unique _ _ _ _ rp Rp low high)); subst R
  have e := low.2.2.1.symm.trans high.2.2.1
  have same := mul_right_cancel₀ (exp_pos (-r*u)).ne' e
  have h := exp_injective (show exp (r*d)=exp (r*D) by linarith only [same])
  exact ⟨rfl,mul_left_cancel₀ rp.ne' h⟩

end InformationTheory
