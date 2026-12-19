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

-- The joint law, not only a marginal: on one face both counts vanish with probability `1/8`,
-- while independent marginals would give `1/16`.
example :
    (𝔼 z : Fin 1 → Bool × Bool × Bool × Bool, (0 : ℝ) ^ (∑ i,
      ((if (z i).1 = (z i).2.1 then 0 else 1) + (if (z i).2.2.1 = (z i).2.2.2 then 0 else 1))) *
      (0 : ℝ) ^ (∑ i,
      ((if (z i).1 = (z i).2.2.1 then 0 else 1) + (if (z i).2.1 = (z i).2.2.2 then 0 else 1)))) =
      1/8 := by
  rw [(joint_directional_influence_enumerator 1 0 0).1]; norm_num

-- With no faces the generating function is `1`, also at `u = v = 0`.
example :
    (𝔼 z : Fin 0 → Bool × Bool × Bool × Bool, (0 : ℝ) ^ (∑ i,
      ((if (z i).1 = (z i).2.1 then 0 else 1) + (if (z i).2.2.1 = (z i).2.2.2 then 0 else 1))) *
      (0 : ℝ) ^ (∑ i,
      ((if (z i).1 = (z i).2.2.1 then 0 else 1) + (if (z i).2.1 = (z i).2.2.2 then 0 else 1)))) =
      1 := by
  rw [(joint_directional_influence_enumerator 0 0 0).1]; norm_num

-- Parity on a one-face labelling where both counts are odd (each equals one).
example :
    let z : Fin 1 → Bool × Bool × Bool × Bool := fun _ => (true, true, true, false)
    (∑ i, ((if (z i).1 = (z i).2.1 then 0 else 1) +
        (if (z i).2.2.1 = (z i).2.2.2 then 0 else 1))) % 2 = 1 ∧
      (∑ i, ((if (z i).1 = (z i).2.2.1 then 0 else 1) +
        (if (z i).2.1 = (z i).2.2.2 then 0 else 1))) % 2 = 1 := by
  intro z
  have h := (joint_directional_influence_enumerator 1 0 0).2 z
  refine ⟨by decide, ?_⟩
  rw [← h]; decide
