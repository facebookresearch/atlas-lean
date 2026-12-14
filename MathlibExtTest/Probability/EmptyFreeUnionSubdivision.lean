/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EmptyFreeUnionSubdivision
import Mathlib.Tactic

/-! # The deterministic entrance mask for fine union subdivisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169. Vadhan compares event probabilities for finite laws. The interpolation and deterministic support core for empty-free union roots are local. -/

namespace EmptyFreeUnionSubdivisionTest
open Finset MathlibExt.Probability.EmptyFreeUnionSubdivision

private noncomputable def h (A : Finset Bool) : ℝ :=
  (if false ∈ A then 1/2 else 0) + (if true ∈ A then 1/2 else 0)

-- A fair choice of two singletons has positive mass in both incompatible inspections.
-- The unbounded-root hypothesis would force a nonempty core in their intersection.
example : ¬(∀ n : ℕ, ∃ m : ℕ, n < m ∧ feasible (fun A ↦ h A ^ (1/(m : ℝ)))) := by
  intro roots
  have nn (A : Finset Bool) : 0 ≤ h A := by unfold h; split_ifs <;> norm_num
  obtain ⟨C, occupied, core⟩ := (interpolate h nn (by simp [h]) roots).2
  obtain ⟨i, hi⟩ := occupied
  have L := (core {false}).mp (by norm_num [h]) hi
  have R := (core {true}).mp (by norm_num [h]) hi
  cases i <;> simp_all

end EmptyFreeUnionSubdivisionTest
