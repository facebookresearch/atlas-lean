/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.UniversalComposability

/-! Tests for UC emulation: a model whose executions ignore the protocol, in which every
protocol UC-emulates every other, and the degenerate quantitative bounds. -/

namespace CSLibExtTest.Crypto.Framework.UniversalComposability

open Cslib.Crypto.Framework (negligibleAdv_zero)
open Cslib.Crypto.Framework.UniversalComposability

/-- A model in which a single bit is output whatever the protocol, the adversary and the
environment are, every machine is time-bounded by everything, and there is one functionality. -/
noncomputable def constModel : ExecutionModel where
  Protocol := ℕ
  Adversary := Unit
  Environment := Unit
  Input := Unit
  Functionality := Unit
  exec _ _ _ _ _ := PMF.pure true
  advTimeBounded _ _ _ := True
  envTimeBounded _ _ _ := True
  idealProtocol _ := 0
  dummyAdversary := ()
  dummyExponent := 0
  dummyAdversary_timeBounded _ := trivial

/-- In that model every protocol UC-emulates every other: the executions are equal, so their
difference is the zero advantage. -/
example (π φ : constModel.Protocol) : constModel.UCEmulates π φ := by
  intro A hA
  refine ⟨A, hA, fun E _ => ⟨fun _ => 0, negligibleAdv_zero, fun κ z => ?_⟩⟩
  simp [constModel]

/-- And so every protocol UC-realizes every functionality there. -/
example (π : constModel.Protocol) (F : constModel.Functionality) : constModel.UCRealizes π F := by
  intro A hA
  refine ⟨A, hA, fun E _ => ⟨fun _ => 0, negligibleAdv_zero, fun κ z => ?_⟩⟩
  simp [constModel]

/-- The dummy adversary is polynomial-time in any model, so the dummy-adversary form of the
definition follows from UC emulation. -/
example (π φ : constModel.Protocol) (h : constModel.UCEmulates π φ) :
    constModel.UCEmulatesDummy π φ :=
  h.ucEmulatesDummy constModel

/-- A protocol UC-emulates itself in any model. -/
example (M : ExecutionModel) (π : M.Protocol) : M.UCEmulates π π := M.ucEmulates_self π

/-- Indistinguishability of an execution from itself. -/
example (M : ExecutionModel) (π : M.Protocol) (E : M.Environment) (A : M.Adversary) :
    M.Indistinguishable π π E A A :=
  ⟨fun _ => 0, negligibleAdv_zero, fun κ z => by simp⟩

/-- An adversary that runs in time `t` at every security parameter is polynomial-time as soon
as `t` is bounded by a power of the parameter from some point on; in the constant model every
adversary runs in every time. -/
example (A : constModel.Adversary) (t : ℕ) : constModel.AdversaryRunsIn A t := fun _ => trivial

/-- Every polynomial-time claim is trivial in the constant model. -/
example (A : constModel.Adversary) : constModel.PolytimeAdversary A := ⟨0, 0, fun _ _ => trivial⟩

end CSLibExtTest.Crypto.Framework.UniversalComposability
