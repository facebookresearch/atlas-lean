/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA120424.Statement

open OpenConjectures.NumberTheory.OeisA120424



example : f 4 = 2 := by decide
example : f 5 = 5 := by decide
example : a 2 = 4 := by decide
example : a 13 = 90 := by decide

example (hg : Filter.Tendsto a Filter.atTop Filter.atTop) (h : unitDifferencesInfinite) : ∃ n > 100, a (n+1)=a n+1 ∨ a n=a (n+1)+1 := by
  obtain ⟨n, hn, hgt⟩ := (h hg).exists_gt 100
  exact ⟨n, hgt, hn⟩
example (hg : Filter.Tendsto a Filter.atTop Filter.atTop) (h : evenTermsHalfDensity) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1/4 : ℝ) < ((Finset.filter (fun k => a k % 2 = 0) (Finset.range n)).card : ℝ)/(n:ℝ) := by
  exact (h hg).eventually (eventually_gt_nhds (by norm_num : (1/4 : ℝ) < 1/2))

example : a 0 = 1 := by decide
example : a 1 = 3 := by decide
