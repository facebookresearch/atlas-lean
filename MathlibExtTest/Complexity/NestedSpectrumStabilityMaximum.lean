/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedSpectrumStabilityMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (p : ℕ → ℝ) (z : p 0 = 1) (e : p (n+1) = 0)
    (d : ∀ j ≤ n, p (j+1) ≤ p j) (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ∃ f : BoolCube n → ℝ, (𝔼 x, f x^2) = 1 ∧ (∀ i, boolInfluence f i = p (i.val+1)) ∧
      ∀ S, boolFourierCoeff n f S ≠ 0 → ∀ i ∈ S, ∀ j : Fin n, j ≤ i → j ∈ S := by
  have h := nested_spectrum_stability_maximum p z e d r hr
  obtain ⟨f,fit,hit⟩ := h.1.1
  refine ⟨f,fit.1,fit.2,?_⟩; intro S hs i hi j le
  have pre := ((h.2 f fit).mp hit) S hs
  rw [pre] at hi ⊢; exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt le (mem_filter.mp hi).2⟩
