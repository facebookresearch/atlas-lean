/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RecruitmentPeakSparsity
import Mathlib.Tactic

open MathlibExt.GameTheory.RecruitmentPeakSparsity

example : payment 3 5=3 ∧ payment 3 1=0 := by decide
