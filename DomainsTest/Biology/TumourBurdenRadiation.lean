/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.TumourBurdenRadiation

/-!
# Tests for tumour burden under exponentially decaying radiation kill

These corollaries exercise zero radiation, positive radiation below the growth threshold,
the threshold itself, and the case with an initial decline and a positive nadir time.

Source: Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA
bounce after prostate cancer brachytherapy", British Journal of Cancer (2016),
https://doi.org/10.1038/bjc.2016.171, Materials and methods, "Mathematical
modelling", Equation (1a).
-/

namespace DomainsTest.Biology.TumourBurdenRadiation

open WantedExt.Biology.TumourBurdenRadiationWanted MeasureTheory Filter Topology Set

example (x : ℝ → ℝ) (hx : x 0 = 3)
    (hODE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rate 2 0 1 t * x t) (Ici 0) t) :
    x 1 = 3 * Real.exp 2 := by
  obtain ⟨_, heq, _⟩ := tumour_burden_exponential_kill 2 0 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx hODE
  simpa [burden, logBurden] using heq 1 (by norm_num)

example (x : ℝ → ℝ) (hx : x 0 = 3)
    (hODE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rate 2 1 1 t * x t) (Ici 0) t) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun t => Real.log (x t)) ∧
      x 0 ≤ x 1 ∧ (∫ t in Ioi (0 : ℝ), Real.exp (-t)) = 1 := by
  obtain ⟨_, _, _, _, _, _, hstrict, hmono, _, _, _, hint, _⟩ :=
    tumour_burden_exponential_kill 2 1 1 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx hODE
  exact ⟨hstrict (by norm_num), hmono (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), by simpa using hint⟩

example (x : ℝ → ℝ) (hx : x 0 = 2)
    (hODE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rate 1 1 1 t * x t) (Ici 0) t) :
    MonotoneOn x (Ici (0 : ℝ)) ∧ x 0 < x 1 := by
  obtain ⟨_, heq, _, _, _, _, _, hmono, _⟩ := tumour_burden_exponential_kill 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx hODE
  refine ⟨hmono (by norm_num), ?_⟩
  rw [hx, heq 1 (by norm_num)]
  have he : 1 < Real.exp (Real.exp (-1)) :=
    Real.one_lt_exp_iff.mpr (Real.exp_pos (-1))
  simpa [burden, logBurden] using mul_lt_mul_of_pos_left he (by norm_num : (0 : ℝ) < 2)

example (x : ℝ → ℝ) (hx : x 0 = 3)
    (hODE : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rate 1 2 2 t * x t) (Ici 0) t) :
    0 < Real.log 2 / 2 ∧
      StrictAntiOn x (Icc 0 (Real.log 2 / 2)) ∧ StrictMonoOn x (Ici (Real.log 2 / 2)) ∧
      x (Real.log 2 / 2) = 3 * Real.exp (Real.log 2 / 2 - 1 / 2) ∧
      Tendsto (fun t => x t * Real.exp (-t)) atTop (𝓝 (3 * Real.exp (-1))) ∧
      Tendsto x atTop atTop := by
  obtain ⟨_, _, _, _, _, _, _, _, hnadir, _, _, _, hscaled, hinfty⟩ :=
    tumour_burden_exponential_kill 1 2 2 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx hODE
  obtain ⟨ht, hanti, hmono, hval⟩ := hnadir (by norm_num)
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  simpa [tStar, htwo] using And.intro ht
    (And.intro hanti (And.intro hmono (And.intro hval (And.intro hscaled hinfty))))

end DomainsTest.Biology.TumourBurdenRadiation
