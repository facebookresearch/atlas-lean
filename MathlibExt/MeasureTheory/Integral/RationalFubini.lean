/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Opposite iterated integrals on the unit square

Integrating a vertical slice of a rational function gives an arctangent integrand.
Antisymmetry negates the answer when the coordinates are interchanged. The singular slice
over the origin has no effect on either outer integral.
-/

public section

open Set MeasureTheory Filter

namespace Real

local notation "K" => (fun x y : ℝ ↦ (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "λ₁" => (volume.restrict I)

/-- **Integral of a nonsingular vertical section of the rational kernel.**
For real $x\ne0$ and $b\ge0$, the Lebesgue integral on $[0,b]$ of
$y\mapsto (x^2-y^2)/(x^2+y^2)^2$ equals $b/(x^2+b^2)$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 1(a),
p. 135, https://measure.axler.net/; the section formula for a general upper endpoint is
derived here by differentiating $y/(x^2+y^2)$. -/
theorem integral_Icc_rational_fubini_section {x b : ℝ} (hx : x ≠ 0) (hb : 0 ≤ b) :
    (∫ y in Icc 0 b, K x y) = b / (x ^ 2 + b ^ 2) := by
  have hpos (y : ℝ) : 0 < x ^ 2 + y ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
    (sq_nonneg _)
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t / (x ^ 2 + t ^ 2)) (K x y) y := by
    convert (hasDerivAt_id y).div (((hasDerivAt_id y).pow 2).const_add (x ^ 2))
      (hpos y).ne' using 1
    · ext t
      simp
    · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
      ring
  have hcont : Continuous (K x) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun y ↦ pow_ne_zero 2 (hpos y).ne'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) (hcont.intervalIntegrable 0 b)]
  simp

private lemma kernel_swap (x y : ℝ) : K y x = -K x y := by
  dsimp
  rw [add_comm (y ^ 2), ← neg_div]
  ring

/-- **The two orders of integration give opposite quarter-pi values.**
Let $K(x,y)=(x^2-y^2)/(x^2+y^2)^2$ on the closed unit square, assigning the value zero at
$(0,0)$. With Lebesgue measure on each copy of $I=[0,1]$,
$\int_I(\int_I K(x,y)\,dy)\,dx=\pi/4$ and $\int_I(\int_I K(x,y)\,dx)\,dy=-\pi/4$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 1(a),
p. 135, https://measure.axler.net/. -/
theorem iterated_integrals_rational_fubini :
    (∫ x in I, ∫ y in I, K x y) = π / 4 ∧ (∫ y in I, ∫ x in I, K x y) = -(π / 4) := by
  have hleft : (∫ x in I, ∫ y in I, K x y) = π / 4 := calc
    _ = ∫ x in I, 1 / (1 + x ^ 2) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx
      simpa [add_comm] using integral_Icc_rational_fubini_section hx (b := 1) zero_le_one
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_one_div_one_add_sq]
      simp [arctan_one]
  refine ⟨hleft, ?_⟩
  calc
    _ = ∫ y in I, ∫ x in I, -(K y x) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ kernel_swap y x)
    _ = -(π / 4) := by simp only [integral_neg, hleft]

/-- **Why the quarter-pi kernel does not satisfy Tonelli or Fubini.**
With $I=[0,1]$, give $I^2$ the product of the two restricted Lebesgue measures. The function
$K(x,y)=(x^2-y^2)/(x^2+y^2)^2$, taken to be zero at $(0,0)$, is not integrable for this
product measure and is not nonnegative almost everywhere for it.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5B, Exercise 1(b),
p. 135, https://measure.axler.net/; the failures of the two hypotheses are made explicit here. -/
theorem rational_fubini_not_integrable_not_nonneg_ae :
    ¬Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2) (λ₁.prod λ₁) ∧
      ¬(∀ᵐ p : ℝ × ℝ ∂λ₁.prod λ₁, 0 ≤ K p.1 p.2) := by
  obtain ⟨hl, hr⟩ := iterated_integrals_rational_fubini
  constructor
  · intro h
    have e := integral_integral_swap (f := K) h
    rw [hl, hr] at e
    linarith [pi_pos]
  · intro h
    have hm : MeasurableSet {p : ℝ × ℝ | 0 ≤ K p.1 p.2} :=
      measurableSet_le measurable_const (by fun_prop)
    have hswap := (Measure.ae_ae_comm (p := fun x y ↦ 0 ≤ K x y) hm).mp (Measure.ae_ae_of_ae_prod h)
    have he := integral_nonneg_of_ae (hswap.mono fun y hy ↦ integral_nonneg_of_ae hy)
    change 0 ≤ ∫ y in I, ∫ x in I, K x y at he
    rw [hr] at he
    linarith [pi_pos]

end Real
