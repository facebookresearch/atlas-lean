/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Linguistics.VoiceOnsetTime
import Mathlib.Tactic.NormNum

open InformationTheory

private noncomputable def testVOT (r v : Option ℝ) : Option ℝ :=
  (voiceOnsetTime (fun _ : Unit ↦ True) (fun _ ↦ r) (fun _ ↦ v) (fun _ ↦ True)).1 ⟨(), trivial⟩

example : testVOT (some 31) (some 24) = some (-7) := by norm_num [testVOT, voiceOnsetTime]
example : testVOT (some 31) (some 35) = some 4 := by norm_num [testVOT, voiceOnsetTime]
example : testVOT (some 31) (some 31) = some 0 := by norm_num [testVOT, voiceOnsetTime]
example : testVOT none (some 31) = none := rfl
example : testVOT (some 31) none = none := rfl
