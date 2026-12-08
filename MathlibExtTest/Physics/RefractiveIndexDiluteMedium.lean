/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.RefractiveIndexDiluteMedium
import Mathlib.Tactic.NormNum

/-!
# Tests for the dilute-medium refractive index

Single active species exercise positive damping, undamped normal dispersion below resonance,
and free-charge specialization with its nonzero quadratic density correction.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume I,
New Millennium Edition, Basic Books, 2010, Section 30-7 and Sections 31-1 to 31-5;
California Institute of Technology online edition:
https://www.feynmanlectures.caltech.edu/I_30.html and
https://www.feynmanlectures.caltech.edu/I_31.html.
-/

open Asymptotics Filter Topology

namespace MathlibExtTest.Physics.RefractiveIndexDiluteMedium

/-- Unit density, charge, mass, permittivity and frequency, with resonance two and damping one,
give positive absorption, attenuated intensity and the stated unique phase velocity. -/
public theorem damped :
    let n : ℂ := 1 + (1 / 2 : ℂ) / (3 + Complex.I);
    -n.im = 1 / 20 ∧
    Complex.exp (Complex.I * (0 - n / 2)) = (Real.exp (-1 / 40) : ℂ) *
      Complex.exp (Complex.I * (-23 / 40 : ℝ)) ∧
    Complex.normSq (Complex.exp (Complex.I * (0 - n / 2))) = Real.exp (-1 / 20) ∧
    Complex.normSq (Complex.exp (Complex.I * (0 - n / 2))) ≤ 1 ∧
    (∀ v : ℝ,
      (∀ t z s : ℝ, (t + s) - (23 / 20) * (z + v * s) / 2 =
        t - (23 / 20) * z / 2) ↔ v = 40 / 23) := by
  have h := MathlibExt.Physics.refractive_index_dilute_medium (ι := Fin 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 1) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have ha := h.2.1
  have hw := h.2.2.2.1 2 (by norm_num)
  have hf := (hw.1 0 1).1
  have hi := (hw.1 0 1).2
  have hb := hw.2.1 0 1 (by norm_num)
  have hv := hw.2.2
  norm_num at ha
  norm_num [Complex.div_re, Complex.normSq_apply] at hv
  norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hf hi
  norm_num at hb
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using ha
  · norm_num
    exact hf
  · norm_num [Complex.normSq_apply]
    exact hi
  · simpa using hb
  · exact hv

/-- An active undamped unit species at frequency one below resonance two has normal dispersion. -/
public theorem undamped :
    1 < (1 + (1 / 2 : ℂ) / 3).re ∧
    0 < deriv (fun ν : ℝ => (1 + (1 / 2 : ℂ) / ((4 - ν ^ 2 : ℝ) : ℂ)).re) 1 := by
  have h := MathlibExt.Physics.refractive_index_dilute_medium (ι := Fin 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 0) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hd := h.2.2.2.2.1 (by norm_num) (by norm_num) ⟨0, by norm_num⟩
  constructor
  · norm_num [Complex.div_re, Complex.normSq_apply]
  · convert hd.2 using 1
    norm_num

/-- A free unit species at frequency one has index one half and a quadratic density error. -/
public theorem free_charges :
    (1 + (1 / 2 : ℂ) / (-1)) = (1 / 2 : ℂ) ∧
    (1 + (1 / 2 : ℂ) / (-1)) ^ 2 = (1 / 4 : ℂ) ∧
    (fun δ : ℝ => (1 - (δ : ℂ) / 2) ^ 2 - ((1 - δ : ℝ) : ℂ))
      =O[𝓝 0] fun δ : ℝ => δ ^ 2 := by
  have h := MathlibExt.Physics.refractive_index_dilute_medium (ι := Fin 1)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hf := h.2.2.2.2.2 (by norm_num)
  norm_num at hf
  refine ⟨by norm_num, by norm_num, ?_⟩
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_neg,
    sub_eq_add_neg,
    div_eq_mul_inv, one_mul] using hf

end MathlibExtTest.Physics.RefractiveIndexDiluteMedium
