/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RootedExtensionTailStrictMonoOnAndBijOnAndTendstoScore
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tests for the positive-excess score monotonicity and asymptotics

At mean `2`: the score is strictly increasing on `(0,∞)` (sampled across the switch point),
every positive value is attained with unique preimage, and the score tends to infinity
(derived from the ratio limit).
-/

@[expose] public section

open Filter ProbabilityTheory.RootedExtension
open scoped Topology

namespace MathlibExtTest.Probability.RootedExtensionTailStrictMonoOnAndBijOnAndTendstoScore

/-- At mean `2` the score is strictly increasing on `(0,∞)`. -/
example : StrictMonoOn (score 2) (Set.Ioi 0) :=
  (strictMonoOn_and_bijOn_and_tendsto_score 2 (by norm_num)).1

/-- The mean-`2` score grows across the switch point: `score 2 1 < score 2 3`. -/
example : score 2 1 < score 2 3 := by
  have h := (strictMonoOn_and_bijOn_and_tendsto_score 2 (by norm_num)).1
  have h1 : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
  have h3 : (3 : ℝ) ∈ Set.Ioi 0 := by
    show (0 : ℝ) < 3
    norm_num
  exact h h1 h3 (by norm_num)

/-- Every positive value is attained at mean `2`: `1` has a positive preimage. -/
example : ∃ t ∈ Set.Ioi (0 : ℝ), score 2 t = 1 := by
  have h := (strictMonoOn_and_bijOn_and_tendsto_score 2 (by norm_num)).2.1
  have hmem : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
  obtain ⟨t, ht, hteq⟩ := h.2.2 hmem
  exact ⟨t, ht, hteq⟩

/-- Preimages at mean `2` are unique on `(0,∞)`. -/
example {a b : ℝ} (ha : a ∈ Set.Ioi (0 : ℝ)) (hb : b ∈ Set.Ioi (0 : ℝ))
    (heq : score 2 a = score 2 b) : a = b := by
  have h := (strictMonoOn_and_bijOn_and_tendsto_score 2 (by norm_num)).2.1
  exact h.2.1 ha hb heq

/-- The mean-`2` score tends to infinity, from the ratio limit. -/
example : Tendsto (score 2) atTop atTop := by
  have hratio := (strictMonoOn_and_bijOn_and_tendsto_score 2 (by norm_num)).2.2
  have hdenom : Tendsto (fun t : ℝ => 2 * t * Real.log t) atTop atTop := by
    have hlog1 : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ Real.log t :=
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
    have h2t : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num)
    have hge : ∀ᶠ t : ℝ in atTop, 2 * t ≤ 2 * t * Real.log t := by
      refine (hlog1.and (eventually_gt_atTop (0 : ℝ))).mono ?_
      intro t ht
      obtain ⟨ht1, ht0⟩ := ht
      have h2t0 : (0 : ℝ) ≤ 2 * t := (mul_pos (by norm_num) ht0).le
      have hle : (2 * t) * 1 ≤ (2 * t) * Real.log t :=
        mul_le_mul_of_nonneg_left ht1 h2t0
      simpa using hle
    exact tendsto_atTop_mono' _ hge h2t
  have hprod := hratio.pos_mul_atTop zero_lt_one hdenom
  have heq : (fun t : ℝ => score 2 t) =ᶠ[atTop]
      fun t : ℝ => (score 2 t / (2 * t * Real.log t)) * (2 * t * Real.log t) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hlogt : (0 : ℝ) < Real.log t := Real.log_pos ht
    have hden : (2 : ℝ) * t * Real.log t ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (by norm_num) ht0) hlogt)
    change score 2 t = (score 2 t / (2 * t * Real.log t)) * (2 * t * Real.log t)
    exact (div_mul_cancel₀ _ hden).symm
  exact (tendsto_congr' heq).mpr hprod

end MathlibExtTest.Probability.RootedExtensionTailStrictMonoOnAndBijOnAndTendstoScore
