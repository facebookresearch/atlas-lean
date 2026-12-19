/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AtomicRouteTieMultiplicity
import Mathlib.Tactic

open MathlibExt.GameTheory.AtomicRouteTieMultiplicity

example : selectLoad (fun _ : Bool => 2) {true} false=2 := by decide
