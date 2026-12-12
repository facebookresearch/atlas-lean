/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.DelegatedPolicyCeiling
import Mathlib.Tactic

open MathlibExt.GameTheory.DelegatedPolicyCeiling

example : loss 1 (1 / 2) = 1 / 12 := by
  have e := (ceiling 1 (by norm_num)).2.1
  norm_num at e ⊢; exact e
