/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LogisticWindowPeakInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real in
example (t : ℝ) (pt : 0<t)
    (peak : ∀ s>0,tanh (2*s)-tanh s≤tanh (2*t)-tanh t ∧
      (tanh (2*s)-tanh s=tanh (2*t)-tanh t ↔ s=t)) :
    ∃ v>0,(tanh (4*v)-tanh (2*v)=tanh (2*t)-tanh t) ∧ v<t ∧
      ∀ s>0,tanh (4*s)-tanh (2*s)≤tanh (4*v)-tanh (2*v) := by
  refine ⟨t/2,half_pos pt,?_,half_lt_self pt,?_⟩
  · rw [show 4*(t/2)=2*t by ring,show 2*(t/2)=t by ring]
  · intro s ps; have h := (peak (2*s) (by positivity)).1
    rw [show 4*s=2*(2*s) by ring,show 4*(t/2)=2*t by ring,show 2*(t/2)=t by ring]; exact h

example (A B t : ℝ) (pa : 0<A) (lt : A<B) (ht : 0<t)
    (p : ∀ s>0,Real.tanh (2*s)-Real.tanh s≤Real.tanh (2*t)-Real.tanh t ∧
      (Real.tanh (2*s)-Real.tanh s=Real.tanh (2*t)-Real.tanh t ↔ s=t))
    (q : ∀ s>0,Real.tanh (B*s)-Real.tanh (A*s)≤Real.tanh (B*t)-Real.tanh (A*t) ∧
      (Real.tanh (B*s)-Real.tanh (A*s)=Real.tanh (B*t)-Real.tanh (A*t) ↔ s=t))
    (eq : Real.tanh (2*t)-Real.tanh t=Real.tanh (B*t)-Real.tanh (A*t)) : A=1 ∧ B=2 := by
  have z := (logistic_window_peak_inverse 1 2 (by norm_num) (by norm_num)).2 A B t pa lt
    ⟨ht,by simpa only [one_mul] using p⟩ ⟨ht,q⟩ (by simpa only [one_mul] using eq)
  exact ⟨z.1.symm,z.2.symm⟩

-- For the logistic CDF the centered-window coverage is exactly the tanh curve.
open Real in
example (a t : ℝ) :
    let F := fun x : ℝ => 1/(1+exp (-2*a*x))
    F t-F (-t)=tanh (a*t) := by
  intro F; let v := exp (a*t); have pos : 0<v := exp_pos _
  have plus : exp (-2*a*(-t))=v^2 := by dsimp [v]; rw [pow_two,←exp_add]; congr 1; ring
  have minus : exp (-2*a*t)=(v^2)⁻¹ := by
    rw [←plus,←exp_neg]; congr 1; ring
  dsimp only [F]; rw [plus,minus,tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg]
  change 1/(1+(v^2)⁻¹)-1/(1+v^2)=((v-v⁻¹)/2)/((v+v⁻¹)/2)
  field_simp; ring
