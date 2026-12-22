/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.IrreduciblePackMenu
import Mathlib.Tactic

open MathlibExt.GameTheory.IrreduciblePackMenu

example : 6 ∈ bills {2} (fun _ => 3) 4 := ⟨[2, 2], by simp, by decide, by decide⟩
