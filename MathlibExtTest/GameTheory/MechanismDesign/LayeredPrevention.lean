/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LayeredPrevention
import Mathlib.Tactic

open MathlibExt.GameTheory.LayeredPrevention

example : paid {1, 3} 4=2 := by decide
