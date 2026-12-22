/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DimensionalNoiseSensitivityEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Set

example {n : ℕ} (hn : 0 < n) (f : BoolCube n → ℝ) (hf : ∀ x, f x=1 ∨ f x= -1) :
    (1-boolNoiseStab (-1/2) f)/2 ≤ 3/4 := by
  have h := (dimensional_noise_sensitivity_envelope hn (3/4) ⟨by norm_num,by norm_num⟩).1.2
    (show (1-boolNoiseStab (1-2*(3/4)) f)/2 ∈ _ from ⟨f,hf,rfl⟩)
  norm_num at h ⊢; exact h
