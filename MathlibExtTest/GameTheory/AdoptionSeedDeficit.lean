/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AdoptionSeedDeficit
import Mathlib.Tactic

open MathlibExt.GameTheory.AdoptionSeedDeficit

example : ¬ Full 2 (fun _ => 3) 1 := by
  rintro ⟨_, f, _, step⟩; have h := step 0; norm_num at h
