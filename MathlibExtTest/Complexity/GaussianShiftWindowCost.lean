/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianShiftWindowCost
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example (G : ℝ → ℝ) (h e : ℝ) (hh : 0 ≤ h)
    (sand : ∀ x, cdf (gaussianReal 0 1) (x - h) - e ≤ G x ∧
      G x ≤ cdf (gaussianReal 0 1) (x + h) + e) (x : ℝ) :
    |G x - cdf (gaussianReal 0 1) x| ≤ 2 * cdf (gaussianReal 0 1) (h / 2) - 1 + e :=
  (gaussian_shift_window_cost h hh).2.1 G e sand x

-- Width zero: every window has mass zero, so the maximum is `0`.
example : IsGreatest {r | ∃ x : ℝ, r = cdf (gaussianReal 0 1) (x + 0) - cdf (gaussianReal 0 1) x}
    0 := by
  have h := (gaussian_shift_window_cost 0 le_rfl).1
  convert h using 1
  norm_num [cdf_gaussianReal_zero]

-- Positive width: the centred window attains `K = 2Φ(h/2) - 1`.
example (h : ℝ) (hh : 0 < h) :
    cdf (gaussianReal 0 1) (h / 2) - cdf (gaussianReal 0 1) (-(h / 2)) =
      2 * cdf (gaussianReal 0 1) (h / 2) - 1 ∧
    2 * cdf (gaussianReal 0 1) (h / 2) - 1 ∈
      {r | ∃ x : ℝ, r = cdf (gaussianReal 0 1) (x + h) - cdf (gaussianReal 0 1) x} := by
  refine ⟨by rw [cdf_gaussianReal_neg]; ring, (gaussian_shift_window_cost h hh.le).1.1⟩

-- Signed deviations: `+K` for the upper translation at `-h/2`, `-K` for the lower one at `h/2`.
example (h : ℝ) :
    cdf (gaussianReal 0 1) (-(h / 2) + h) - cdf (gaussianReal 0 1) (-(h / 2)) =
      2 * cdf (gaussianReal 0 1) (h / 2) - 1 ∧
    cdf (gaussianReal 0 1) (h / 2 - h) - cdf (gaussianReal 0 1) (h / 2) =
      -(2 * cdf (gaussianReal 0 1) (h / 2) - 1) := by
  rw [show -(h / 2) + h = h / 2 by ring, show h / 2 - h = -(h / 2) by ring,
    cdf_gaussianReal_neg]
  constructor <;> ring

-- The upper translation, with zero slack, satisfies the sandwich; its least uniform
-- deviation from `Φ` is exactly `K`.
example (h : ℝ) (hh : 0 ≤ h) :
    IsLeast {c : ℝ | ∀ x, |cdf (gaussianReal 0 1) (x + h) - cdf (gaussianReal 0 1) x| ≤ c}
      (2 * cdf (gaussianReal 0 1) (h / 2) - 1) := by
  have T := gaussian_shift_window_cost h hh
  refine ⟨fun x => ?_, fun c hc => T.2.2 c hc⟩
  have sand : ∀ y, cdf (gaussianReal 0 1) (y - h) - 0 ≤ cdf (gaussianReal 0 1) (y + h) ∧
      cdf (gaussianReal 0 1) (y + h) ≤ cdf (gaussianReal 0 1) (y + h) + 0 := fun y =>
    ⟨by rw [sub_zero]; exact monotone_cdf _ (by linarith), by rw [add_zero]⟩
  simpa using T.2.1 (fun y => cdf (gaussianReal 0 1) (y + h)) 0 sand x
