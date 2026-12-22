/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.StableSpliceImplications
import Mathlib.Tactic

open MathlibExt.GameTheory.StableSpliceImplications

example : splice (Equiv.refl Bool) (Equiv.refl Bool) id id (fun _ => rfl) (fun _ => rfl)
    ({true} : Set Bool) false=false := by simp [splice]
