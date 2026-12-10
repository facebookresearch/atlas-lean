/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Tests for vanishing solutions of scalar linear equations

* The coefficient may be unbounded: a solution of `d' = t d` on `ℝ` that vanishes at `0` vanishes
  everywhere.
* Preconnectedness cannot be dropped: on `(-∞, 0) ∪ (0, ∞)` the function that is `0` on the left
  and `eᵗ` on the right solves `d' = d` and vanishes at `-1` but not at `1`.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearUniqueness

open Set

/- An unbounded coefficient on the whole line. -/
example {d : ℝ → ℝ} (hd : ∀ t, HasDerivAt d (t * d t) t) (h0 : d 0 = 0) (t : ℝ) : d t = 0 :=
  MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_univ continuous_id.continuousOn
    (fun t _ => hd t) (mem_univ 0) h0 t (mem_univ t)

-- `0` on `(-∞, 0)` and `eᵗ` on `[0, ∞)`.
private noncomputable def splitSolution (t : ℝ) : ℝ :=
  if t < 0 then 0 else Real.exp t

private theorem hasDerivAt_splitSolution {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt splitSolution (1 * splitSolution t) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hev : splitSolution =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [splitSolution, mem_Iio.mp hs]
    rw [hev.hasDerivAt_iff]
    simpa [splitSolution, h] using hasDerivAt_const t (0 : ℝ)
  · have hev : splitSolution =ᶠ[nhds t] Real.exp := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [splitSolution, not_lt.mpr (le_of_lt (mem_Ioi.mp hs))]
    rw [hev.hasDerivAt_iff]
    simpa [splitSolution, not_lt.mpr h.le] using Real.hasDerivAt_exp t

/- Without preconnectedness the conclusion fails. -/
example : ∃ (I : Set ℝ) (d g : ℝ → ℝ), ContinuousOn g I ∧ (∀ t ∈ I, HasDerivAt d (g t * d t) t) ∧
    (-1 : ℝ) ∈ I ∧ d (-1) = 0 ∧ (1 : ℝ) ∈ I ∧ d 1 ≠ 0 := by
  refine ⟨{t | t ≠ 0}, splitSolution, fun _ => 1, continuousOn_const,
    fun t ht => hasDerivAt_splitSolution ht, by norm_num, by simp [splitSolution], by norm_num,
    ?_⟩
  simp [splitSolution, (Real.exp_pos 1).ne']

end MathlibExtTest.Analysis.ODE.ScalarLinearUniqueness
