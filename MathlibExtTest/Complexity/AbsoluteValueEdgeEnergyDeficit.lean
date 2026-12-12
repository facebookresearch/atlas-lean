/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AbsoluteValueEdgeEnergyDeficit
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (pos : ∀ x, 0 < f x) :
    boolTotalInfluence f=boolTotalInfluence (fun x => |f x|) :=
  ((absolute_value_edge_energy_deficit f).2.2 (fun x => (pos x).ne')).mpr (Or.inl pos)
