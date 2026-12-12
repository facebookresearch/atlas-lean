/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AnonymousPairCountProjection
import Mathlib.Tactic

open Real InformationTheory

-- Excess equal-bit counts force an iid fitted pair despite arbitrary heterogeneity
-- being allowed. Its TV distance from the specified count law is one quarter.
example : let V := fun h : ℝ => let x := 1/2-h; let y := 1/2+h
      (|3/8-(1-x)*(1-y)|+|1/4-(x*(1-y)+y*(1-x))|+|3/8-x*y|)/2
    V 0=1/4 ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1/2 → (V h=1/4 ↔ h=0) := by
  intro V
  have h := anonymous_pair_count_projection (3/8) (1/4) (3/8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have val := h.2.1; norm_num at val
  refine ⟨by norm_num [V],?_⟩; intro x hx hx'
  have opt := (h.2.2.2 x ⟨hx,by linarith,by linarith⟩).2
  norm_num at opt; exact opt
