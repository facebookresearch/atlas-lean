/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.MultipleAccessCapacity

@[expose] public section

namespace InformationTheory

open Filter

/-- **Operational definition of the two-user discrete memoryless MAC capacity region.**
For finite input and output alphabets, `MACCode` has positive block length and message counts,
separate encoders, and a joint decoder. Its `averageError` averages the memoryless block law
against independent uniform messages and counts an incorrect message pair as an error.
The capacity region is the intersection, over positive error tolerances, of closures of the
rate pairs achievable at every sufficiently large block length, with nonnegative rates in
bits per channel use and separate message-size lower bounds. The finite-block rate sets are
coordinatewise downward closed within the nonnegative quadrant.

Source: Y. Polyanskiy and Y. Wu, *Lecture Notes on Information Theory*, MIT 6.441,
Spring 2016, Definition 26.1, specialized to a memoryless channel.
<https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf> -/
private theorem_wanted macCapacityRegion_operational
    {α β γ : Type*} [Finite α] [Finite β] [Fintype γ] (W : α × β → PMF γ) :
    (macCapacityRegion W =
      ⋂ ε > (0 : ℝ), closure {r : ℝ × ℝ | ∀ᶠ n in atTop,
        0 ≤ r.1 ∧ 0 ≤ r.2 ∧
          ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
            (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
            (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε}) ∧
    (∀ (n : ℕ) (ε : ℝ) (r s : ℝ × ℝ),
      r ∈ {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
          (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
          (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε} →
      0 ≤ s.1 → 0 ≤ s.2 → s.1 ≤ r.1 → s.2 ≤ r.2 →
      s ∈ {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
          (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
          (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε})

end InformationTheory
