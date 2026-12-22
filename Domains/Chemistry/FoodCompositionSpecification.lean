/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-! # Simple acceptance of a reported moisture reading -/

namespace WantedExt.Chemistry.FoodCompositionSpecification

/-- **Simple acceptance of a moisture reading.** For real tolerance limits
`0 ≤ T_L ≤ T_U ≤ 100`, accept a reported value `y` exactly when
`T_L ≤ y ∧ y ≤ T_U`. Both limits are included; `y` and the limits are
expressed as wet-basis moisture percentages. This rule is about the reported
value, not the unknown true moisture. The hypotheses specify valid limits; the
closed-interval test itself does not use their proofs.

Source: JCGM 106:2012, §3.3.5 Note 1 and §8.2.1, specialized here to a
two-sided wet-basis moisture specification. -/
public def simple_acceptance (T_L T_U : ℝ)
    (_h_lower : 0 ≤ T_L) (_h_order : T_L ≤ T_U) (_h_upper : T_U ≤ 100) :
    {accept : ℝ → Prop // ∀ y : ℝ, accept y ↔ y ∈ Set.Icc T_L T_U} :=
  ⟨fun y => y ∈ Set.Icc T_L T_U, fun _ => Iff.rfl⟩

end WantedExt.Chemistry.FoodCompositionSpecification
