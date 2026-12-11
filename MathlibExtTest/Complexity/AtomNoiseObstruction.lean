/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AtomNoiseObstruction
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (r : Set.Icc (0 : ℝ) 1) :=
  atom_noise_obstruction (A := Bool) ⟨fun _ => 1 / 2, by simp⟩ (by intro; norm_num) false
    ⟨by norm_num, by norm_num⟩ 4 (by norm_num) r
