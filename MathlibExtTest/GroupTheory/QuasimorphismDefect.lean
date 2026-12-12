/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.QuasimorphismDefect

/-!
# Tests for the space of quasimorphisms

A homomorphism `ℤ → ℝ` has defect zero, so it lies in `Q(ℤ)`, and the submodule structure
gives sums and real multiples of quasimorphisms.
-/

namespace MathlibExtTest.GroupTheory.QuasimorphismDefect

open MathlibExt.GroupTheory.QuasimorphismDefectWanted

/-- The inclusion of the integers, viewed multiplicatively, into the reals. -/
private noncomputable def incl : Multiplicative ℤ → ℝ := fun g => ((Multiplicative.toAdd g : ℤ) : ℝ)

private theorem quasimorphismDefect_incl : quasimorphismDefect incl = 0 := by
  simp [quasimorphismDefect, incl]

example : incl ∈ (quasimorphismSpace (Multiplicative ℤ)).1 := by
  rw [(quasimorphismSpace (Multiplicative ℤ)).2]
  change quasimorphismDefect incl < ⊤
  rw [quasimorphismDefect_incl]
  exact ENNReal.zero_lt_top

example (φ ψ : Multiplicative ℤ → ℝ) (hφ : IsQuasimorphism φ) (hψ : IsQuasimorphism ψ)
    (c : ℝ) : IsQuasimorphism (φ + c • ψ) := by
  rw [← (quasimorphismSpace (Multiplicative ℤ)).2] at hφ hψ ⊢
  exact Submodule.add_mem _ hφ (Submodule.smul_mem _ c hψ)

example : IsQuasimorphism (0 : Multiplicative ℤ → ℝ) := by
  rw [← (quasimorphismSpace (Multiplicative ℤ)).2]
  exact Submodule.zero_mem _

end MathlibExtTest.GroupTheory.QuasimorphismDefect
