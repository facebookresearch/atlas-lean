/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PolicyMemoryWindows
import Mathlib.Tactic

open MathlibExt.GameTheory.PolicyMemoryWindows

example : window (fun t : ℕ => t) 2 1 (2 : Fin 3) = 0 := rfl
