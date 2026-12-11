/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unequal improper iterated integrals

The elementary antiderivative in the second variable changes sign when the variables are
interchanged. Cutting off the outer variable avoids any need for a proper integral of the
exceptional section through the origin.
-/

@[expose] public section

open Set Filter MeasureTheory Real
open scoped Topology Real

namespace ImproperIteratedIntegral

/-- **A rational integrand singular at the corner of a square.**
For $(x,y)\ne(0,0)$ set $K(x,y)=(x^2-y^2)/(x^2+y^2)^2$, and assign value zero at the origin.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.6, p. 107. The value at the singular corner is set here for the total function. -/
noncomputable def cornerKernel (x y : ℝ) : ℝ := (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

private theorem transpose (x y : ℝ) : cornerKernel y x = -cornerKernel x y := by
  unfold cornerKernel; rw [add_comm (y ^ 2) (x ^ 2), ← neg_div]; ring

private theorem inner_y {x : ℝ} (hx : x ≠ 0) :
    (∫ y in (0 : ℝ)..1, cornerKernel x y) = 1 / (1 + x ^ 2) := by
  have hpos (y : ℝ) : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t / (x ^ 2 + t ^ 2)) (cornerKernel x y) y := by
    have H := (hasDerivAt_id y).div ((hasDerivAt_pow 2 y).const_add (x ^ 2)) (hpos y)
    convert H using 1
    · rfl
    · simp [cornerKernel]; ring
  have hc : Continuous (cornerKernel x) := by
    unfold cornerKernel; fun_prop (disch := simp [hpos])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable _ _)]
  simp [add_comm]

/-- **The two section integrals away from the singular corner.**
For every nonzero real $s$, integration from zero to one of $K(s,y)$ in $y$ gives
$1/(1+s^2)$, whereas integration of $K(x,s)$ in $x$ gives $-1/(1+s^2)$, where
$K(x,y)=(x^2-y^2)/(x^2+y^2)^2$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.6, p. 107. The section evaluations for all nonzero real parameters are derived here. -/
theorem section_integrals {s : ℝ} (hs : s ≠ 0) :
    (∫ y in (0 : ℝ)..1, cornerKernel s y) = 1 / (1 + s ^ 2) ∧
    (∫ x in (0 : ℝ)..1, cornerKernel x s) = -(1 / (1 + s ^ 2)) := by
  refine ⟨inner_y hs, ?_⟩
  rw [show (fun x => cornerKernel x s) = fun x => -cornerKernel s x from funext (transpose s),
    intervalIntegral.integral_neg, inner_y hs]

private theorem cutoff (a : ℝ) :
    (∫ x in a..1, ∫ y in (0 : ℝ)..1, cornerKernel x y) = π / 4 - arctan a ∧
    (∫ y in a..1, ∫ x in (0 : ℝ)..1, cornerKernel x y) = -(π / 4 - arctan a) := by
  have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  constructor
  · calc
      _ = ∫ x in a..1, 1 / (1 + x ^ 2) := intervalIntegral.integral_congr_ae
        (h₀.mono fun x hx _ => (section_integrals hx).1)
      _ = _ := by rw [integral_one_div_one_add_sq, arctan_one]
  · calc
      _ = ∫ y in a..1, -(1 / (1 + y ^ 2)) := intervalIntegral.integral_congr_ae
        (h₀.mono fun y hy _ => (section_integrals hy).2)
      _ = _ := by rw [intervalIntegral.integral_neg, integral_one_div_one_add_sq, arctan_one]

/-- **Opposite values for the two improper iterated integrals.**
Take $K(x,y)=(x^2-y^2)/(x^2+y^2)^2$ off the origin and $K(0,0)=0$. On the unit square, integrate
one variable from zero to one, integrate the remaining variable from $\varepsilon$ to one, and
let $\varepsilon\downarrow0$. Integrating $x$ first gives $-\pi/4$; integrating $y$ first gives
$\pi/4$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.6, p. 107. The signed values solve the requested computations. -/
theorem improper_iterated_integral_limits :
    Tendsto (fun a : ℝ => ∫ y in a..1, ∫ x in (0 : ℝ)..1, cornerKernel x y)
        (𝓝[>] 0) (𝓝 (-(π / 4))) ∧
    Tendsto (fun a : ℝ => ∫ x in a..1, ∫ y in (0 : ℝ)..1, cornerKernel x y)
        (𝓝[>] 0) (𝓝 (π / 4)) := by
  have hc : Continuous (fun a : ℝ => π / 4 - arctan a) := by fun_prop
  have H : Tendsto (fun a : ℝ => π / 4 - arctan a) (𝓝[>] 0) (𝓝 (π / 4)) := by
    simpa only [arctan_zero, sub_zero] using
      (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0) |>.tendsto
  exact ⟨H.neg.congr (fun a => (cutoff a).2.symm), H.congr (fun a => (cutoff a).1.symm)⟩

/-- **Failure of Lebesgue integrability on the unit square.**
The corner kernel $K(x,y)=(x^2-y^2)/(x^2+y^2)^2$, with $K(0,0)=0$, is not Lebesgue integrable
on the closed unit square.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.6, p. 107. The nonintegrability conclusion is derived here from the computed values. -/
theorem not_integrableOn_unit_square :
    ¬IntegrableOn (Function.uncurry cornerKernel) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro h
  have hs : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have he := intervalIntegral_intervalIntegral_swap (F := cornerKernel)
    (h.mono_set (prod_mono hs hs))
  rw [(cutoff 0).1, (cutoff 0).2, arctan_zero, sub_zero] at he
  linarith [pi_pos]

end ImproperIteratedIntegral
