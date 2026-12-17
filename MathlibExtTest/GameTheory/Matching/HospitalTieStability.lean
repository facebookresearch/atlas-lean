/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.HospitalTieStability
import Mathlib.Tactic

open MathlibExt.GameTheory.HospitalTieStability

example : ¬Clear 4 {0, 2} := by
  intro h; have e := h 2 (by decide) 1 (by decide) (by decide); omega
