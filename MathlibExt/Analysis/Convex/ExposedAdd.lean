/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Maximizers on a pointwise sum -/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace ContinuousLinearMap

/-- **Maximizers of a continuous linear functional on a Minkowski sum.** The maximizers of a fixed
continuous linear functional on the pointwise sum of two sets are exactly the sums of its
maximizers on the two sets. No attainment or convexity is assumed. -/
theorem toExposed_add {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (f : E →L[ℝ] ℝ) (s t : Set E) : f.toExposed (s + t) = f.toExposed s + f.toExposed t := by
  ext z
  constructor
  · intro hz
    change z ∈ s + t ∧ ∀ w ∈ s + t, f w ≤ f z at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hz.1
    refine Set.mem_add.mpr ⟨a, ⟨ha, ?_⟩, b, ⟨hb, ?_⟩, rfl⟩
    · intro c hc
      have h := hz.2 (c + b) (Set.mem_add.mpr ⟨c, hc, b, hb, rfl⟩)
      exact le_of_add_le_add_right (by simpa only [map_add] using h)
    · intro d hd
      have h := hz.2 (a + d) (Set.mem_add.mpr ⟨a, ha, d, hd, rfl⟩)
      exact le_of_add_le_add_left (by simpa only [map_add] using h)
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hz
    change a ∈ s ∧ ∀ c ∈ s, f c ≤ f a at ha
    change b ∈ t ∧ ∀ d ∈ t, f d ≤ f b at hb
    refine ⟨Set.mem_add.mpr ⟨a, ha.1, b, hb.1, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp hw
    simpa only [map_add] using add_le_add (ha.2 c hc) (hb.2 d hd)

end ContinuousLinearMap
