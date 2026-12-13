/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ReciprocalSuspension
import Mathlib.GroupTheory.FreeGroup.Reduce

open SuspensionBasis ReciprocalSuspension

-- Distinct positive reciprocals give noncommuting classes, even arbitrarily far out
-- along the convergent sequence. The limit meridian itself contributes no generator.
example (i j : ℕ) (ne : i ≠ j) :
    ¬ Commute (circuit limitPoint (term i)) (circuit limitPoint (term j)) ∧
      circuit limitPoint limitPoint = 1 := by
  obtain ⟨⟨e, mark⟩, _, _⟩ := free_countable
  refine ⟨fun h ↦ ne (FreeGroup.eq_of_commute_of_of ?_), circuit_self _⟩
  rw [← mark i, ← mark j] at h
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h.map e.symm.toMonoidHom
