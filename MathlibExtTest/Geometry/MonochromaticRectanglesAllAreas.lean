/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.MonochromaticRectanglesAllAreas

open MathlibExt.Geometry.MonochromaticRectanglesAllAreasErdosProblem189Wanted

noncomputable section

private def a : ℂ := 0
private def b : ℂ := ⟨1, 1⟩
private def c : ℂ := ⟨1 / 2, 3 / 2⟩
private def d : ℂ := ⟨-1 / 2, 1 / 2⟩

-- The rotated edges (1, 1) and (-1/2, 1/2) are perpendicular and their lengths multiply to 1.
example : d = a + (c - b) ∧
    (b - a).re * (c - b).re + (b - a).im * (c - b).im = 0 ∧
    Complex.normSq (b - a) * Complex.normSq (c - b) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> norm_num [a, b, c, d]
  · norm_num [a, b, c, Complex.sub_re, Complex.sub_im]
  · norm_num [a, b, c, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

private def scaledSquare (z : ℂ) : ℂ := (↑(3 / 2 : ℝ) : ℂ) * z ^ 2

-- Compute two floor pairs before taking residues, including a negative nonintegral coordinate.
-- The colours of b and d then differ: (0, 3) and (0, 4).
example : (⌊(scaledSquare b).re⌋ % 5, ⌊(scaledSquare b).im⌋ % 5) = ((0, 3) : ℤ × ℤ) ∧
    (⌊(scaledSquare d).re⌋ % 5, ⌊(scaledSquare d).im⌋ % 5) = ((0, 4) : ℤ × ℤ) := by
  have hbRe : ⌊(scaledSquare b).re⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, b, pow_two, Complex.mul_re, Complex.mul_im]
  have hbIm : ⌊(scaledSquare b).im⌋ = 3 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, b, pow_two, Complex.mul_re, Complex.mul_im]
  have hdRe : ⌊(scaledSquare d).re⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, d, pow_two, Complex.mul_re, Complex.mul_im]
  have hdIm : ⌊(scaledSquare d).im⌋ = -1 := by
    rw [Int.floor_eq_iff]
    norm_num [scaledSquare, d, pow_two, Complex.mul_re, Complex.mul_im]
  rw [hbRe, hbIm, hdRe, hdIm]
  decide

example (h : colourClassContainsRectanglesOfEveryArea) : False :=
  colourClassContainsRectanglesOfEveryArea_refuted h
