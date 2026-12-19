/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.AtomicTollImplementation
import Mathlib.Tactic

open MathlibExt.GameTheory.AtomicTollImplementation

example : Stable 2 1 1 0 2 (fun j => (j : ℝ) - 1) := by norm_num [Stable]
example : ¬ Stable 2 2 1 0 2 (fun j => (j : ℝ) - 1) := by norm_num [Stable]
example : Stable 3 2 1 0 3 (fun _ => 0) ∧ Stable 3 3 1 0 3 (fun _ => 0) := by norm_num [Stable]
