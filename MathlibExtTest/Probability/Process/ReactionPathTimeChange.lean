/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.IntegratedIntensityClock
public import MathlibExt.Probability.Process.ReactionPathTimeChange
import Mathlib.Tactic.NormNum

open Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange.Test

open WantedExt.Biology.LocalCommonReactionPathWanted

-- Large, different endpoint rates do not change the accumulated intensity in a cell.
private noncomputable def endpointRates (t : ℝ≥0) : ℝ≥0 := if t ∈ Ioo 1 2 then 3 else 100

example : intensityClock endpointRates 1 2 = 3 := by
  have h := intensityClock_eq_mul_of_const_on (s := 1) (t := 2) (c := 3)
    (a := endpointRates) (by norm_num) (fun t ht ↦ by simp only [endpointRates, ite_eq_left ht])
  have hsub : (2 : ℝ≥0) - 1 = 1 := NNReal.coe_injective (by
    rw [NNReal.coe_sub (by norm_num)]
    norm_num)
  simpa only [hsub, mul_one] using h

-- The time change can move an interior jump while fixing both endpoints and time zero.
example : ∃ g : ℝ≥0 ≃o ℝ≥0, g 0 = 0 ∧ g 2 = 2 ∧ g 3 = 4 ∧ g 5 = 5 ∧
    ∀ x, |((g x : ℝ≥0) : ℝ) - (x : ℝ)| ≤ 1 := by
  obtain ⟨g, h, hf, hd⟩ := ReactionPathTimeChange.exists_retime_support_Ioo
    (a := 2) (b := 5) (u := 3) (v := 4) (by norm_num [mem_Ioo]) (by norm_num [mem_Ioo])
  refine ⟨g, hf 0 ?_, hf 2 ?_, h, hf 5 ?_, fun x ↦ ?_⟩
  · norm_num [mem_Ioo]
  · norm_num [mem_Ioo]
  · norm_num [mem_Ioo]
  · have hx : |((g x : ℝ≥0) : ℝ) - (x : ℝ)| ≤ |(4 : ℝ) - 3| := hd x
    exact hx.trans_eq (by norm_num)

end ProbabilityTheory.ReactionTimeChange.Test
