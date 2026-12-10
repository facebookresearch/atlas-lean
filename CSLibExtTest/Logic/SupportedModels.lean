/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.SupportedModels

/-!
# Tests for supported models

Apply `MathlibExt.Logic.SupportedModelsWanted.supportedModels_selfLoop` to `true ← true` over
`Bool`: `∅` and `{true}` are supported models, while `{false}` and `{true, false}` are not.
The latter interpretation is a model, and `∅ ⊂ {true}` witnesses failure of minimality.
-/

namespace CSLibExtTest.Logic.SupportedModels

open Cslib.LogicProgramming MathlibExt.Logic.SupportedModelsWanted

private def selfLoop : NormalProgram Bool := {GroundRule.ofLists true [true] []}

example : IsSupportedModel selfLoop ∅ := by
  exact ((supportedModels_selfLoop true).1 ∅).mpr (Or.inl rfl)

example : IsSupportedModel selfLoop {true} := by
  exact ((supportedModels_selfLoop true).1 {true}).mpr (Or.inr rfl)

example : ¬IsSupportedModel selfLoop {false} := by
  rw [selfLoop, (supportedModels_selfLoop true).1 {false}]
  simp

example : ¬IsSupportedModel selfLoop {true, false} := by
  intro h
  have hc := ((supportedModels_selfLoop true).1 {true, false}).mp h
  have hf : false ∈ ({true, false} : Set Bool) := by simp
  rcases hc with he | he <;> simp [he] at hf

example : selfLoop.IsModel {true, false} := by
  simp [selfLoop, NormalProgram.IsModel, GroundRule.Satisfies, GroundRule.BodyHolds,
    GroundRule.ofLists]

example : (∅ : Set Bool) ⊂ {true} := by
  exact (supportedModels_selfLoop true).2

end CSLibExtTest.Logic.SupportedModels
