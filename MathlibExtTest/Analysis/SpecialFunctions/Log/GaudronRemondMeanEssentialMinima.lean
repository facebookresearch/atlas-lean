/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.GaudronRemondMeanEssentialMinima

open Real

-- The case split, restated.
example (g : ℕ) (hg : 1 ≤ g) (S R x h D : ℝ) (hSR : S ≤ R)
    (hR : R ≤ 11 * max 1 (max h (log D)))
    (hkey : g = 1 ∨ x ≤ 1 / 2141 →
      S ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x * max 1 (max h (log D))) :
    S ≤ 23 * (g : ℝ) ^ (2 * g + 6) * x * max 1 (max h (log D)) :=
  GaudronRemond.meanEssentialMinima_le_of_matrixLemma_of_keyTheorem g hg S R x h D hSR hR hkey

-- For `g = 1` the key theorem alone gives the bound.
example (S R x h D : ℝ) (hSR : S ≤ R) (hR : R ≤ 11 * max 1 (max h (log D)))
    (hkey : S ≤ 23 * x * max 1 (max h (log D))) :
    S ≤ 23 * x * max 1 (max h (log D)) := by
  have := GaudronRemond.meanEssentialMinima_le_of_matrixLemma_of_keyTheorem 1 le_rfl S R x h D
    hSR hR (fun _ ↦ by norm_num; exact hkey)
  norm_num at this
  exact this
