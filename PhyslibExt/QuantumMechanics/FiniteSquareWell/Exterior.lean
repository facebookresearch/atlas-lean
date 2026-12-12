/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FiniteSquareWell.Transfer
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.LinearCombination

/-!
# Square-integrability on the exterior of the well

## i. Overview

Translation preserves the square integral. For an oscillating tail a quarter-period
translation gives the orthogonal quadrature, whose square norm complements the original
to a constant. For a hyperbolic tail, subtracting its decaying component isolates the
growing component.
-/

open Set MeasureTheory Real

namespace FiniteSquareWell

private theorem constant_tail {t : ℝ} {c : ℂ}
    (h : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioi t))) : c = 0 := by
  simpa [memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
    using h

/-- Exponential decay away from a finite interface is square-integrable on the right half-line.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem memLp_right_decay (t : ℝ) {k : ℝ} (hk : 0 < k) :
    MemLp (fun x : ℝ => (exp (-k * (x - t)) : ℂ)) 2 (volume.restrict (Ioi t)) := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
  have h := (exp_neg_integrableOn_Ioi t (b := 2 * k) (by positivity)).const_mul (exp (2 * k * t))
  refine h.congr (.of_forall fun x => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, sq]
  congr 1
  ring

/-- A square-integrable affine tail has zero value and slope at its initial interface.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem affine_tail_vanishes {u : ℝ → ℂ} {t : ℝ} {A B : ℂ} (h : MemLp u 2 volume)
    (hu : ∀ x ≥ t, u x = A + B * (x - t : ℝ)) : A = 0 ∧ B = 0 := by
  have hh : MemLp (fun x => u (x + 1)) 2 volume :=
    h.comp_measurePreserving (measurePreserving_add_right volume 1)
  have hB : B = 0 := by
    apply constant_tail (t := t)
    apply ((hh.sub h).mono_measure Measure.restrict_le_self).ae_eq
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    change u (x + 1) - u x = B
    rw [hu _ (by linarith [hx.out] : t ≤ x + 1), hu _ hx.le]
    push_cast
    ring
  refine ⟨?_, hB⟩
  apply constant_tail (t := t)
  apply (h.mono_measure Measure.restrict_le_self).ae_eq
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => by simp [hu x hx.le, hB])

private theorem rotation_norm (A B : ℂ) (θ : ℝ) :
    ‖A * cos θ + B * sin θ‖ ^ 2 + ‖A * (-sin θ : ℝ) + B * cos θ‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
  linear_combination (A.re ^ 2 + A.im ^ 2 + B.re ^ 2 + B.im ^ 2) * sin_sq_add_cos_sq θ

/-- A square-integrable oscillatory tail has both quadratures zero, even for complex
amplitudes.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem oscillatory_tail_vanishes {u : ℝ → ℂ} {t k : ℝ} {A B : ℂ} (hk : 0 < k)
    (h : MemLp u 2 volume) (hu : ∀ x ≥ t, u x = A * cos (k * (x - t)) + B * sin (k * (x - t))) :
    A = 0 ∧ B = 0 := by
  let δ := π / (2 * k)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh : MemLp (fun x => u (x + δ)) 2 volume :=
    h.comp_measurePreserving (measurePreserving_add_right volume δ)
  have H := h.norm.integrable_sq.add hh.norm.integrable_sq
  have hconst : IntegrableOn (fun _ : ℝ => ‖A‖ ^ 2 + ‖B‖ ^ 2) (Ioi t) := by
    apply H.integrableOn.congr_fun _ measurableSet_Ioi
    intro x hx
    change ‖u x‖ ^ 2 + ‖u (x + δ)‖ ^ 2 = _
    have harg : k * (x + δ - t) = k * (x - t) + π / 2 := by dsimp [δ]; field_simp; ring
    rw [hu _ hx.le, hu _ (by linarith [hx.out] : t ≤ x + δ), harg,
      cos_add_pi_div_two, sin_add_pi_div_two]
    exact rotation_norm A B _
  have hz : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 0 := by
    simpa [integrableOn_const_iff] using hconst
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖B‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A‖])⟩

/-- For a square-integrable exponential tail, the hyperbolic sine coefficient is the
negative of the hyperbolic cosine coefficient. Hence the entire tail is decaying.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, §16-5, https://www.feynmanlectures.caltech.edu/III_16.html#Ch16-S5. -/
public theorem exponential_tail_decays {u : ℝ → ℂ} {t k : ℝ} {A B : ℂ} (hk : 0 < k)
    (h : MemLp u 2 volume) (hu : ∀ x ≥ t, u x = A * cosh (k * (x - t)) + B * sinh (k * (x - t))) :
    B = -A ∧ ∀ x ≥ t, u x = A * exp (-k * (x - t)) := by
  let μ := volume.restrict (Ioi t)
  let C := (A + B) / 2
  let D := (A - B) / 2
  have he (x : ℝ) (hx : t ≤ x) : u x = C * exp (k * (x - t)) + D * exp (-k * (x - t)) := by
    rw [hu x hx, cosh_eq, sinh_eq, neg_mul]
    dsimp [C, D]
    push_cast
    ring
  have hg : MemLp (fun x => C * (exp (k * (x - t)) : ℂ)) 2 μ := by
    have hd := (memLp_right_decay t hk).const_mul D
    apply ((h.mono_measure Measure.restrict_le_self).sub hd).ae_eq
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    change u x - D * _ = _
    rw [he _ hx.le, add_sub_cancel_right]
  have hC : C = 0 := by
    apply constant_tail (t := t)
    apply hg.of_le aestronglyMeasurable_const
    apply (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp (mul_nonneg hk.le (sub_nonneg.mpr hx.le)))
  have hB : B = -A := by
    change (A + B) / 2 = 0 at hC
    linear_combination 2 * hC
  refine ⟨hB, fun x hx => ?_⟩
  have hD : D = A := by dsimp [D]; rw [hB]; ring
  rw [he x hx, hC, zero_mul, zero_add, hD]

end FiniteSquareWell
