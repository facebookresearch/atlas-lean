/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SerreFibration

open unitInterval

-- Disk lifting does not assert a unique lift. The projection of the square has lifts
-- with the same initial point but distinct endpoints for the constant path at zero.
example : (ContinuousMap.fst : C(I × I, I)).IsSerreFibration := by
  intro n g H h
  refine ⟨H.prodMk (ContinuousMap.snd.comp (g.comp ContinuousMap.snd)), ?_, fun _ ↦ rfl⟩
  intro x
  exact Prod.ext (h x) rfl

example : ∃ l₁ l₂ : C(I, I × I), l₁ 0 = l₂ 0 ∧ l₁ 1 ≠ l₂ 1 ∧
    ∀ t, (l₁ t).1 = 0 ∧ (l₂ t).1 = 0 := by
  refine ⟨.const _ (0, 0), (ContinuousMap.const I (0 : I)).prodMk (.id I), rfl, ?_,
    fun _ ↦ ⟨rfl, rfl⟩⟩
  exact fun e ↦ zero_ne_one (congrArg Prod.snd e)
