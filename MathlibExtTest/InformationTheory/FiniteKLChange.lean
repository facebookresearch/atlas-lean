/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteKLChange
import MathlibExtTest.InformationTheory.FiniteEntropy

/-! # A point mass learned from a fair binary prediction -/

open InformationTheory Real
open MathlibExtTest.InformationTheory.FiniteEntropy

-- The other outcome has zero true and updated mass; the surviving log ratio is log 2.
example : (klDiv (PMF.pure true).toMeasure fair.toMeasure).toReal -
    (klDiv (PMF.pure true).toMeasure (PMF.pure true).toMeasure).toReal = log 2 := by
  rw [toReal_klDiv_sub_toReal_klDiv (fun t h ↦ by simp [fair] at h) (fun _ h ↦ h),
    Fintype.sum_bool]
  simp [fair_apply]
