/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExchangeablePanelPairRegion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (y : ℝ) :
    (∃ p : Fin 4 → ℝ, ((∀ j,0≤p j) ∧ ∑ j,p j=1 ∧ (∑ j,p j*j.val)=3/2) ∧
      (∑ j,p j*ProbabilityTheory.hypergeometricReal 3 j.val 2 2)=y) ↔ y∈Set.Icc (1/6:ℝ) (1/2) := by
  have h := (count_law_second_factorial_moment_range (N := 3) (a := 1) (by decide) (by decide)
    (1/2) ⟨by norm_num,by norm_num⟩).2 y
  norm_num at h ⊢; exact h
