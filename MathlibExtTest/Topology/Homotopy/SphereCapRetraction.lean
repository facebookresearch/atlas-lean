/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.SphereCapRetraction
import Mathlib.Tactic

noncomputable section
open Set Metric SphereTracks
open scoped unitInterval

-- The retraction is idempotent, even when a cap is used in an infinite-dimensional sphere.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : sphere (0 : E) 1)
    {R : ℝ} (hR : 0 < R) (h1 : R ≤ 1) :
    ∃ F : C(I × sphere (0 : E) 1, I × sphere (0 : E) 1),
      (∀ p, F (F p) = F p) ∧ ∀ p, R ≤ dist p.2 a → F p = (0, p.2) := by
  obtain ⟨F, bot, mark, sides, outside⟩ := cap a hR h1
  refine ⟨F, fun p ↦ ?_, outside⟩
  rcases h : F p with ⟨t, x⟩
  rcases sides p with ht | hx
  · rw [h] at ht; change t = 0 at ht; subst t; exact bot x
  · rw [h] at hx; change x = a at hx; subst x; exact mark t

end
