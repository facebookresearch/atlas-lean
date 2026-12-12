/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.ConstantFieldMembraneIonTransport
import Mathlib.Tactic.NormNum

/-! # Regression checks for the constant-field membrane transport model -/

open WantedExt.Biology

private noncomputable def zeroVoltageModel :=
  constant_field_membrane_ion_transport_model 1 1 1 1 1 1 2 5 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def nonzeroVoltageModel :=
  constant_field_membrane_ion_transport_model 1 1 1 1 1 1 2 5 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : zeroVoltageModel.val.1.1 0 = 2 := by
  obtain ⟨_, _, _, _, _, h, _, _, _⟩ := zeroVoltageModel.property
  simpa only [one_mul] using h

example : nonzeroVoltageModel.val.1.1 1 = 5 := by
  obtain ⟨_, _, _, _, _, _, h, _, _⟩ := nonzeroVoltageModel.property
  simpa only [one_mul] using h
