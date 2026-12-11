/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RecursiveMajorityEvaluation
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example : (recursiveMajorityRun 1 (fun _ => 0) (fun a => decide (a 0 ≠ 0))).2 = 2 := by decide
example (x : (Fin 3 → Fin 3) → Bool) := (recursive_majority_evaluation 3).2.1 x
