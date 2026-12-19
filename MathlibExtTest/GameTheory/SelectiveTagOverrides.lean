/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SelectiveTagOverrides
import Mathlib.Tactic

open MathlibExt.GameTheory.SelectiveTagOverrides

example : fixed (fun _ : Fin 2 => (3:ℤ)) (fun _ => 0) 1 = 3 := by decide
