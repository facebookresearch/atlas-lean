/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CyclicLadderLemma
import Mathlib.Tactic

/-!
# Tests for the cyclic lemma for real partial sums

On the numbers `-1, 1, 2, 1` (the example of Takács, *Theory of Random Fluctuations*, Chapter II,
§19), whose cyclic shifts have the partial sums `(0, -1, 0, 2, 3)`, `(0, 1, 3, 4, 3)`,
`(0, 2, 3, 2, 3)` and `(0, 1, 0, 1, 3)`: values of `shiftPartialSum`, the positive shift at the
last minimizer `1`, the terminal-maximal shift `0` with its two strict ascending ladder indices
`3` and `4`, and the count of the lemma. Then the exchangeable consequences for a constant
sequence of random variables, which is exchangeable under every measure.
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped ENNReal
open MathlibExt.Probability.CyclicLadderLemma
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace MathlibExtTest.Probability.CyclicLadderLemma

/-- The numbers `-1, 1, 2, 1`, followed by zeros. -/
def takacs : ℕ → ℝ := fun i => if i = 0 then -1 else if i = 1 then 1 else if i = 2 then 2 else
  if i = 3 then 1 else 0

/-- The partial sums of the shift by `3`, `(1, -1, 1, 2)`, at `k = 2` and `k = 4`. -/
example : shiftPartialSum takacs 4 3 2 = 0 ∧ shiftPartialSum takacs 4 3 4 = 3 := by
  constructor <;> norm_num [shiftPartialSum, sum_range_succ, takacs]

/-- The last minimizer of `(0, -1, 0, 2)` is `1`, and the partial sums of the shift by `1`,
`(1, 3, 4, 3)`, are positive. -/
example : ∀ k ∈ Icc 1 4, 0 < shiftPartialSum takacs 4 1 k := by
  intro k hk
  refine shiftPartialSum_pos_of_isLastMinimizer takacs ?_ (by norm_num) ?_ ?_
    (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
  · norm_num [shiftPartialSum, sum_range_succ, takacs]
  · intro k hk
    interval_cases k <;> norm_num [shiftPartialSum, sum_range_succ, takacs]
  · intro k hk1 hk2
    interval_cases k <;> norm_num [shiftPartialSum, sum_range_succ, takacs]

/-- The ladder indices `3` and `4` of the shift by `0`, with partial sums `(0, -1, 0, 2, 3)`. -/
theorem isStrictLadderIndex_takacs :
    IsStrictLadderIndex (shiftPartialSum takacs 4 0) 3 ∧
      IsStrictLadderIndex (shiftPartialSum takacs 4 0) 4 ∧
      ¬ IsStrictLadderIndex (shiftPartialSum takacs 4 0) 2 := by
  refine ⟨⟨by norm_num, fun i hi => ?_⟩, ⟨by norm_num, fun i hi => ?_⟩, fun h => ?_⟩
  · interval_cases i <;> norm_num [shiftPartialSum, sum_range_succ, takacs]
  · interval_cases i <;> norm_num [shiftPartialSum, sum_range_succ, takacs]
  · have := h.2 0 (by norm_num)
    norm_num [shiftPartialSum, sum_range_succ, takacs] at this

open scoped Classical in
/-- The shift by `0` is terminal-maximal, so its number of strict ascending ladder indices is the
number of terminal-maximal shifts, which is at least `1`. -/
example : 1 ≤ ((range 4).filter fun j => IsStrictLadderIndex (shiftPartialSum takacs 4 j) 4).card ∧
    ((Icc 1 4).filter (IsStrictLadderIndex (shiftPartialSum takacs 4 0))).card =
      ((range 4).filter fun j => IsStrictLadderIndex (shiftPartialSum takacs 4 j) 4).card := by
  have hpos : 0 < shiftPartialSum takacs 4 0 4 := by
    norm_num [shiftPartialSum, sum_range_succ, takacs]
  obtain ⟨h1, h2⟩ := card_strictLadderIndex_eq_card_terminal takacs hpos
  exact ⟨h1, h2 0 (by norm_num) isStrictLadderIndex_takacs.2.1⟩

/-- A constant sequence of random variables is exchangeable under every measure. -/
theorem isExchangeable_const {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) (n : ℕ) (P : Measure Ω) :
    IsExchangeable (fun _ _ => c) n P := fun _ => rfl

/-- The consequences of the cyclic lemma for a constant sequence of random variables. -/
example {Ω : Type*} [MeasurableSpace Ω] (c : ℝ) (P : Measure Ω) :
    (3 : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum (fun _ _ => c) 3 ω} ≤
        P {ω | ∀ k ∈ Icc 1 3, 0 < randomWalkPartialSum (fun _ _ => c) k ω} ∧
      ∑ r ∈ Icc (1 : ℕ) 3, (r : ℝ≥0∞)⁻¹ *
          P {ω | IsStrictLadderEpoch (fun k => randomWalkPartialSum (fun _ _ => c) k ω) r 3} =
        (3 : ℝ≥0∞)⁻¹ * P {ω | 0 < randomWalkPartialSum (fun _ _ => c) 3 ω} := by
  exact_mod_cast exchangeable_cyclic_ladder (fun _ => measurable_const) (by norm_num : 0 < 3)
    (isExchangeable_const (Ω := Ω) c 3 P)

end MathlibExtTest.Probability.CyclicLadderLemma
