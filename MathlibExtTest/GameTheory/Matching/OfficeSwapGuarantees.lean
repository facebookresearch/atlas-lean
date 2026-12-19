/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.OfficeSwapGuarantees
import Mathlib.Tactic

open MathlibExt.GameTheory.OfficeSwapGuarantees

example : net 3 (fun _ : Bool => 1) (fun _ => 2) ∅=3 := by simp [net]
