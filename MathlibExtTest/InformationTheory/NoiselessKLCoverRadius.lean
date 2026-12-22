/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoiselessKLCoverRadius
import Mathlib.Tactic

open InformationTheory Finset

-- Two arbitrary centers on five symbols cannot guarantee mass 1/2 everywhere,
-- but two normalized centers can guarantee 1/3.
example : let attainable := fun t : ℝ => ∃ Q : Fin 2 → Fin 5 → ℝ,
      (∀ j x, 0 ≤ Q j x) ∧ (∀ j, ∑ x, Q j x = 1) ∧ ∀ x, ∃ j, t ≤ Q j x
    attainable (1/3) ∧ ¬ attainable (1/2) := by
  intro attainable
  have h := noiseless_kl_cover_radius 5 2 3 (by decide) (by decide) (by decide) (by decide)
  have win : attainable (1/((3:ℕ):ℝ)) := h.1
  refine ⟨?_,?_⟩
  · simpa only [Nat.cast_ofNat] using win
  · intro bad; have e := h.2 bad; norm_num at e
