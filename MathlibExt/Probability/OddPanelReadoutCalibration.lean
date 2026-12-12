/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A common noisy majority readout at three odd panel sizes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority amplification, pp. 22–23. Vadhan amplifies decisions by
independent repetition. This inverse problem allows unknown readout errors and proves finite
calibration.
-/

@[expose] public section
namespace MathlibExt.Probability.OddPanelReadoutCalibration

/-- **Detector probabilities for one, three and five independent majority votes.**
Each vote has success probability $p$. A negative majority gives readout level $f$, and a
positive majority raises it by $g$. The same two detector levels are used at every size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority amplification, pp. 22–23. Vadhan uses majority amplification. The
three-size observation with one faulty readout is defined here. -/
def panel (p f g : ℝ) :=
  let q := 1-p
  (f+g*p,f+g*(p^3+3*p^2*q),f+g*(p^5+5*p^4*q+10*p^3*q^2))

/-- **The change of majority-readout increments calibrates a nonfair coin.**
Assume the unknown vote probability is strictly between zero and one and differs from
one half. With strictly positive detector gain, the sign of the first increment identifies
the side of one half, and the increment ratio gives three times the Bernoulli variance.
These determine the bias, then both detector levels. A fair vote instead allows distinct
valid detectors with identical readings on the three panels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, repetition and majority amplification, pp. 22–23. Vadhan analyzes the reliability of
repeated independent decisions. The inverse from three noisy majority measurements is proved
here. -/
theorem identify (p f g : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (ng : 0 < g) (nf : p ≠ 1 / 2) :
    let D := panel p f g
    (D.2.2-D.2.1)/(D.2.1-D.1)=3*p*(1-p) ∧ (0 < D.2.1-D.1 ↔ 1/2 < p) ∧
      (∀ u a b : ℝ,u∈Set.Ioo (0:ℝ) 1 → 0 < b → panel u a b=D → u=p ∧ a=f ∧ b=g) ∧
      panel (1/2) (1/4) (1/2)=panel (1/2) (1/8) (3/4) := by
  intro D
  have inc (p f g : ℝ) : let E := panel p f g
      E.2.1-E.1=g*p*(1-p)*(2*p-1) ∧ E.2.2-E.2.1=(3*p*(1-p))*(E.2.1-E.1) := by
    intro E; dsimp [E,panel]; constructor <;> ring
  obtain ⟨first,second⟩ := inc p f g; change D.2.1-D.1=_ at first
  have pp := mul_pos (mul_pos ng hp.1) (sub_pos.mpr hp.2)
  have h : 2*p-1≠0 := by intro e; apply nf; linarith
  have nz : D.2.1-D.1≠0 := by rw [first]; exact mul_ne_zero pp.ne' h
  refine ⟨(div_eq_iff nz).mpr second,?_,?_,by norm_num [panel]⟩
  · rw [first,mul_pos_iff_of_pos_left pp]; constructor <;> intro e <;> linarith
  · intro u a b hu hb obs; obtain ⟨s,t⟩ := inc u a b; rw [obs] at s t
    have var := mul_right_cancel₀ nz (t.symm.trans second)
    have pr : (u-p)*(u+p-1)=0 := by linear_combination -var/3
    have upp := mul_pos (mul_pos hb hu.1) (sub_pos.mpr hu.2)
    have equal : u=p := by
      rcases mul_eq_zero.mp pr with v|v; · exact sub_eq_zero.mp v
      have alt : 2*u-1= -(2*p-1) := by linarith only [v]
      have kill : (g*p*(1-p)+b*u*(1-u))*(2*p-1)=0 := by rw [alt] at s; linear_combination s-first
      exact ((mul_ne_zero (add_pos pp upp).ne' h) kill).elim
    subst u; have bg : b=g := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hp.1.ne' (sub_pos.mpr hp.2).ne') h)
      linear_combination first-s
    have value := congrArg Prod.fst obs; change a+b*p=f+g*p at value
    exact ⟨rfl,by rw [bg] at value; linarith only [value],bg⟩

end MathlibExt.Probability.OddPanelReadoutCalibration
