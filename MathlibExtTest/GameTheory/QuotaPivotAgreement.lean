/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.QuotaPivotAgreement
import Mathlib.Tactic

open MathlibExt.GameTheory.QuotaPivotAgreement

example : Layout (fun _ : Unit => 2) 3 (fun _ => 1) := by
  constructor <;> simp_all
