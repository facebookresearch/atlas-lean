/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MotilitySourceSink

/-! Tests for the source–sink reduction: a parameter set in the page's regime, the value of
the critical motility, the coexistence fixed point below it, and the signs of the
linearization at extinction on both sides of the threshold. -/

namespace DomainsTest.Biology.Ecology.MotilitySourceSink

open Domains.Biology.Ecology.MotilitySourceSink

/-- Death rate `1`, division rate `3/2`, unit carrying capacity and motility `1/2`: the
regime `δ < r < 2δ` with `ν` below the critical motility `1`. -/
noncomputable def slowParams : Parameters where
  r := 3 / 2
  δ := 1
  ν := 1 / 2
  K := 1

/-- The same landscape with motility `2`, above the critical motility. -/
noncomputable def fastParams : Parameters where
  r := 3 / 2
  δ := 1
  ν := 2
  K := 1

theorem hypotheses_slow : Hypotheses slowParams := by
  refine ⟨by norm_num [slowParams], by norm_num [slowParams], by norm_num [slowParams],
    by norm_num [slowParams], by norm_num [slowParams]⟩

theorem hypotheses_fast : Hypotheses fastParams := by
  refine ⟨by norm_num [fastParams], by norm_num [fastParams], by norm_num [fastParams],
    by norm_num [fastParams], by norm_num [fastParams]⟩

/-- The critical motility of this landscape is `1`. -/
theorem criticalMotility_slow : slowParams.criticalMotility = 1 := by
  norm_num [Parameters.criticalMotility, slowParams]

/-- With motility `1/2` the coexistence fixed point is `(1/9, 1/27)`. -/
theorem fixedPoint_slow :
    slowParams.sourceFixedPoint = 1 / 9 ∧ slowParams.sinkFixedPoint = 1 / 27 := by
  constructor
  · norm_num [Parameters.sourceFixedPoint, slowParams]
  · norm_num [Parameters.sinkFixedPoint, Parameters.sourceFixedPoint, slowParams]

/-- It is positive, as the threshold predicts. -/
theorem sourceFixedPoint_pos_slow : 0 < slowParams.sourceFixedPoint := by
  rw [hypotheses_slow.sourceFixedPoint_pos_iff, criticalMotility_slow]
  norm_num [slowParams]

/-- With motility `2` the source component of the fixed point is negative, so no positive
coexistence state exists. -/
theorem sourceFixedPoint_neg_fast : fastParams.sourceFixedPoint = -1 / 9 := by
  norm_num [Parameters.sourceFixedPoint, fastParams]

/-- At the low motility extinction is linearly unstable: the determinant is negative. -/
theorem originDeterminant_neg_slow : ¬ 0 < slowParams.originDeterminant := by
  rw [hypotheses_slow.originDeterminant_pos_iff, criticalMotility_slow]
  norm_num [slowParams]

/-- At the high motility extinction is linearly stable: positive determinant, negative
trace. -/
theorem originStable_fast :
    0 < fastParams.originDeterminant ∧ fastParams.originTrace < 0 := by
  refine ⟨?_, hypotheses_fast.originTrace_neg⟩
  norm_num [Parameters.originDeterminant, fastParams]

end DomainsTest.Biology.Ecology.MotilitySourceSink
