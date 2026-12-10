/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MinimaxGroup
import Mathlib.Algebra.Group.PUnit

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted

-- The trivial group is minimax, through the series with no factors.
example : IsMinimax Unit :=
  ⟨0, fun _ => ⊤, Subgroup.eq_bot_of_subsingleton ⊤, rfl, fun i => i.elim0⟩

-- A minimax series ends at the whole group.
example (G : Type) [Group G] (h : IsMinimax G) :
    ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G), H (Fin.last n) = ⊤ := by
  obtain ⟨n, H, -, hn, -⟩ := h
  exact ⟨n, H, hn⟩
