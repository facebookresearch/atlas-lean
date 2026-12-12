/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

/-! Tests for the absolute-spectrum module: a parameter set in the regime, the boundary
parabola at the origin, the minimal speed, the two absolute-spectrum half-lines as real
instances, and the weighted dispersion edges at and above `c*`. -/

open Set

namespace DomainsTest.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion.Params

/-- `D_i = 4`, `D_g = 1/2`, `λ = 1`: `D_i > 4 D_g > 0`, so `c* = 2√4 = 4`. Here `c = 5 > c*`. -/
noncomputable def P : Params := { Di := 4, Dg := 1 / 2, lam := 1, c := 5 }

theorem admissible_P : P.Admissible :=
  ⟨by norm_num [P], by norm_num [P], by norm_num [P]⟩

/-- The minimal speed of this landscape is `4`. -/
theorem minimalSpeed_P : P.minimalSpeed = 4 := by
  rw [minimalSpeed]
  have : Real.sqrt (P.lam * P.Di) = 2 := by
    rw [show P.lam * P.Di = (2 : ℝ) ^ 2 by norm_num [P], Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

/-- The leading boundary parabola is `λ = 1` at `k = 0`. -/
theorem essBoundary_P : P.essBoundary true 0 = (1 : ℂ) := by
  simp [P]

/-- **A real instance:** with `c = 5 > c* = 4`, the leading absolute spectrum
`{Λ ≤ 1 − 25/16}` lies in the closed left half-line. -/
theorem absSpectrum_true_P : P.absSpectrum true ⊆ Set.Iic 0 := by
  rw [P.absSpectrum_true_subset_iff admissible_P]
  norm_num [P]

/-- The absolute spectrum really is the equal-real-part set: it is the closed half-line
`{Λ ≤ 1 − 25/16}`. -/
theorem absSpectrum_eq_P :
    P.absSpectrum true = {Λ : ℝ | Λ ≤ P.lam - P.c ^ 2 / (4 * P.Di)} := by
  rw [P.absSpectrum_eq true (by norm_num [Params.farD, P])]
  rfl

/-- The weight `ν = c/(2 D_i)` moves the leading edge furthest. -/
theorem furthest_P (ν : ℝ) :
    P.lam - P.c ^ 2 / (4 * P.Di) ≤ P.weightedRightEdge true ν :=
  P.weightedRightEdge_true_ge admissible_P ν

/-- The trailing absolute spectrum always lies in the open left half-line. -/
theorem absSpectrum_false_P : P.absSpectrum false ⊆ Set.Iio 0 :=
  P.absSpectrum_false_subset admissible_P

/-- **A real instance:** above the minimal speed, the weight `ν = c/(2 D_i) = 5/8` makes both
weighted dispersion edges negative, with the leading one equal to `1 − 25/16`. -/
theorem weighted_P :
    P.weightedEdge (P.c / (2 * P.Di)) < 0 ∧
      P.weightedRightEdge true (P.c / (2 * P.Di)) = P.lam - P.c ^ 2 / (4 * P.Di) := by
  refine P.exists_weight_of_minimalSpeed_lt admissible_P ?_
  rw [minimalSpeed_P]; norm_num [P]

/-- **The corrected interval:** with `c = 5`, `c* = 4`, the interval is `(1/4, 1)`, and
`ν = 1/2` inside it makes both weighted edges negative — whereas `ν = 6/5`, admitted by the
source's misprinted upper endpoint, leaves the leading edge at `0.76 > 0`. -/
theorem interval_P : P.weightedEdge (1 / 2) < 0 := by
  refine P.weightedEdge_neg_of_mem_interval admissible_P (by rw [minimalSpeed_P]; norm_num [P])
    ?_ ?_
  · rw [minimalSpeed_P]
    have : Real.sqrt ((5 : ℝ) ^ 2 - 4 ^ 2) = 3 := by
      rw [show (5 : ℝ) ^ 2 - 4 ^ 2 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [P]; rw [this]; norm_num
  · rw [minimalSpeed_P]
    have : Real.sqrt ((5 : ℝ) ^ 2 - 4 ^ 2) = 3 := by
      rw [show (5 : ℝ) ^ 2 - 4 ^ 2 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [P]; rw [this]; norm_num

/-- The misprinted endpoint's weight `ν = 6/5` indeed fails: the leading edge is positive. -/
theorem misprint_witness : 0 < P.weightedRightEdge true (6 / 5) := by
  show (0:ℝ) < P.Di * (6 / 5) ^ 2 - P.c * (6 / 5) + P.lam
  norm_num [P]

/-- At the minimal speed the best weight leaves the leading edge exactly at `0`. -/
theorem marginal_P :
    (∀ ν : ℝ, 0 ≤ ({ Di := 4, Dg := 1 / 2, lam := 1, c := 4 } : Params).weightedRightEdge
        true ν) ∧
      ({ Di := 4, Dg := 1 / 2, lam := 1, c := 4 } : Params).weightedRightEdge true
        (4 / (2 * 4)) = 0 := by
  refine ({ Di := 4, Dg := 1 / 2, lam := 1, c := 4 } : Params).marginal_at_minimalSpeed
    ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  show (4 : ℝ) = 2 * Real.sqrt (1 * 4)
  rw [show (1 : ℝ) * 4 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end DomainsTest.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
