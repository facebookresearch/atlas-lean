/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.PathDetour

/-! # Interior points of the three successive detour edges -/

open UnitIntervalDetour
noncomputable section
namespace PathDetourTest

private abbrev J := unitInterval

-- At these three parameters the detour is halfway along each of its successive edges.
example : let a : J := ⟨1 / 6, by norm_num, by norm_num⟩
    let b : J := ⟨1 / 2, by norm_num, by norm_num⟩
    let c : J := ⟨5 / 6, by norm_num, by norm_num⟩
    ((u a).val, (v a).val) = (1 / 2, 0) ∧ ((u b).val, (v b).val) = (1, 1 / 2) ∧
      ((u c).val, (v c).val) = (1 / 2, 1) := by
  norm_num [u, v, clip, Set.projIcc]

-- Before clamping, evolving the phase has already moved the endpoints outside the interval.
example (s : J) : phase s 0 = -s.val ∧ phase s 1 = 1 + s.val := by
  constructor
  · simp [phase]
  · simp [phase]; ring

end PathDetourTest
