/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConvergentMirrorFormulas
import Mathlib.Tactic

private noncomputable abbrev g : GenContFract ℝ := ⟨2, Stream'.Seq.ofList [⟨1, 3⟩, ⟨1, 4⟩]⟩

-- For [2;3,4] both mirror ratios are nonintegral and they differ from one another.
example : g.nums 2 / g.nums 1 = 30 / 7 ∧ g.dens 2 / g.dens 1 = 13 / 3 := by
  have h := g.convergent_mirror_formulas (fun i ↦ if i = 0 then 3 else 4) (by norm_num [g]) 1
    (by intro i hi; interval_cases i <;> exact ⟨rfl, by norm_num⟩)
  change (4 + (3 + (2 + (0 : ℝ)⁻¹)⁻¹)⁻¹ = _ ∧ 4 + (3 + (0 : ℝ)⁻¹)⁻¹ = _) at h
  rw [← h.1, ← h.2]; norm_num
