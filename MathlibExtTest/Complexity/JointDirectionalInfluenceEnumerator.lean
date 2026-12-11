/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.JointDirectionalInfluenceEnumerator
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (s : ℕ) (u : ℝ) :
    (𝔼 z : Fin s → Bool × Bool × Bool × Bool, u ^ (∑ i,
      ((if (z i).1 = (z i).2.1 then 0 else 1) + (if (z i).2.2.1 = (z i).2.2.2 then 0 else 1)))) =
      ((1 + u^2 + 1 + u^2 + 4*u)/8)^s := by
  simpa using (joint_directional_influence_enumerator s u 1).1
