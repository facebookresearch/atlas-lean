/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedExtremeBitCalibration
import Mathlib.Tactic

open Real Set InformationTheory

-- These two assay frequencies recover prevalence 1/4 and flip probability 1/6.
example (p e : ℝ) (hp : p∈Icc 0 1) (he : e∈Ico 0 (1/2))
    (orBit : 11/24=e+(1-2*e)*(2*p-p^2)) (andBit : 5/24=e+(1-2*e)*p^2) :
    p=1/4 ∧ e=1/6 := by
  have h := (paired_extreme_bit_calibration (11/24) (5/24)).2 p e ⟨hp,he,orBit,andBit⟩
  norm_num at h; exact h
