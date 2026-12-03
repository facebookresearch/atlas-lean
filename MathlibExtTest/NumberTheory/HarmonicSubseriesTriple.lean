/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicSubseriesTriple
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open MathlibExt.NumberTheory.HarmonicSubseriesTripleInteriorErdosProblem268Wanted

example (A : Set ℕ) : harmonicTriple A =
    (∑' n : A, (1 : ℝ) / (n : ℕ), ∑' n : A, (1 : ℝ) / ((n : ℕ) + 1),
      ∑' n : A, (1 : ℝ) / ((n : ℕ) + 2)) := rfl

example : harmonicTriple (∅ : Set ℕ) = (0, 0, 0) := by
  let _ : IsEmpty (↑(∅ : Set ℕ)) := ⟨fun n => n.property⟩
  simp [harmonicTriple, tsum_empty]

example : ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧
    ∀ z ∈ U, ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
      Summable (fun n : A => (1 : ℝ) / (n : ℕ)) ∧ z = harmonicTriple A := by
  let S := {z : ℝ × ℝ × ℝ | ∃ A : Set ℕ, A.Infinite ∧ 0 ∉ A ∧
    Summable (fun n : A => (1 : ℝ) / (n : ℕ)) ∧ z = harmonicTriple A}
  have hn : (interior S).Nonempty := harmonicTriplesHaveInterior_holds
  exact ⟨interior S, isOpen_interior, hn, fun z hz => interior_subset hz⟩
