/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomSignSequenceShared

namespace RandomSignSequenceSharedTest

open MeasureTheory MathlibExt.Probability.RandomSignSequenceShared

/-- Each term of a random sign sequence has absolute value `1` almost surely. -/
example {Ω : Type*} [MeasureSpace Ω] {ε : ℕ → Ω → ℝ} (h : IsRandomSignSequence ε) (k : ℕ) :
    ∀ᵐ ω, |ε k ω| = 1 := by
  filter_upwards [h.2.2.1 k] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

/-- The constant sequence `0` is not a random sign sequence: the event `{ε k = 1}` is empty, so it
cannot have probability `1/2`. -/
example {Ω : Type*} [MeasureSpace Ω] :
    ¬ IsRandomSignSequence (fun _ _ => (0 : ℝ) : ℕ → Ω → ℝ) := by
  rintro ⟨-, -, -, h⟩
  have h0 := h 0
  simp only [zero_ne_one, Set.ofPred_false, measure_empty] at h0
  exact absurd h0.symm (by simp)

end RandomSignSequenceSharedTest
