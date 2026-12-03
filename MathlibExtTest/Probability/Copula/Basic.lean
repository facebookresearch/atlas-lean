/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability

namespace MathlibExtTest.Probability.Copula.Basic

/-- The independence copula `u v` is a copula. -/
example : IsCopula fun u v : ℝ => u * v := isCopula_mul

/-- The comonotone copula `min u v` is a copula. -/
example : IsCopula fun u v : ℝ => min u v := isCopula_min

/-- `(u + v) / 2` is not grounded (`(0 + 1) / 2 ≠ 0`), so it is not a copula. -/
example : ¬ IsCopula fun u v : ℝ => (u + v) / 2 := fun h => by
  have := h.zero_left 1 ⟨zero_le_one, le_rfl⟩
  norm_num at this

/-- A copula is `1`-Lipschitz: on the square, `C(0.75, v) - C(0.25, v) ≤ 0.5`. -/
example {C : ℝ → ℝ → ℝ} (h : IsCopula C) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    C (3 / 4) v - C (1 / 4) v ≤ 1 / 2 := by
  have := h.sub_le_left (u₁ := 1 / 4) (u₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) hv
  linarith

/-- The uniform law on `[0, 1]` has a continuous distribution function. -/
example : Continuous (cdf (volume.restrict (Icc (0 : ℝ) 1))) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero _ x).2 ?_
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) zero_le

/-- The probability integral transform fixes the uniform law on `[0, 1]`. -/
example : (volume.restrict (Icc (0 : ℝ) 1)).map (fun x => cdf (volume.restrict (Icc (0 : ℝ) 1)) x) =
    volume.restrict (Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine map_cdf_eq_uniform _ (continuous_iff_continuousAt.2 fun x => ?_)
  refine (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero _ x).2 ?_
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) zero_le

/-- **Sklar's theorem on a product law.** For two independent uniform laws on `[0, 1]`, the copula
given by `exists_unique_isCopula_measureReal_Iic_prod` is the independence copula `u v` on the
unit square. -/
example : ∃ C : ℝ → ℝ → ℝ, IsCopula C ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, C u v = u * v := by
  set U := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hU : Continuous (cdf U) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine (CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero _ x).2 ?_
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq Real.volume_singleton) zero_le
  have hfst : (U.prod U).fst = U := by simp
  have hsnd : (U.prod U).snd = U := by simp
  obtain ⟨C, hC, -, huniq⟩ := exists_unique_isCopula_measureReal_Iic_prod (U.prod U)
    (by rw [hfst]; exact hU) (by rw [hsnd]; exact hU)
  refine ⟨C, hC, fun u hu v hv => (huniq _ isCopula_mul (fun t c => ?_) u hu v hv).symm⟩
  rw [hfst, hsnd, measureReal_prod_prod, cdf_eq_real, cdf_eq_real]

end MathlibExtTest.Probability.Copula.Basic
