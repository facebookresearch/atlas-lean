/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FixationOdds
import Mathlib.Tactic

open MathlibExt.GameTheory.FixationOdds

example : Harmonic 0 (fun _ => 0) (fun j => (j : ℝ) / 2) := by norm_num [Harmonic]
