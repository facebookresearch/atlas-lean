/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReversedEdgeRepair
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (g : (Fin 1 → Bool) → Bool) (h : Monotone g) :
    1 ≤ 2 * (𝔼 x : Fin 1 → Bool, if (!x 0) = g x then (0:ℝ) else 1) := by
  have H := (reversed_edge_repair (fun x : Fin 1 → Bool => !x 0)).2 g h 0
  simpa using H
