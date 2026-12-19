/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Maps.ClosedDiscreteTests
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A closed hyperbola whose projection loses a limit point -/

open Set Filter Topology Function

namespace ClosedDiscreteTestsTest

-- Lebl I v6.3, §7.5, Exercise 7.5.3(a), p. 294, is an instance of Mathlib's closure theorem.
example {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (hf : Continuous f)
    (S : Set X) : f '' closure S ⊆ closure (f '' S) := image_closure_subset_closure_image hf

private def H : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}

private theorem closed_H : IsClosed H := isClosed_eq (continuous_fst.mul continuous_snd)
  continuous_const

private theorem projected_H : Prod.fst '' H = ({0} : Set ℝ)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩ he
    change a * b = 1 at hab
    change a = 0 at he
    simp [he] at hab
  · intro hx
    exact ⟨(x, x⁻¹), mul_inv_cancel₀ (show x ≠ 0 from hx), rfl⟩

-- Exercise 7.5.3(b): even a continuous surjection can give strict inclusion on a closed set.
example : Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧ Surjective (Prod.fst : ℝ × ℝ → ℝ) ∧
    Prod.fst '' closure H ⊂ closure (Prod.fst '' H) := by
  refine ⟨continuous_fst, fun x ↦ ⟨(x, 0), rfl⟩, ?_⟩
  rw [closed_H.closure_eq, projected_H, closure_compl_singleton]
  exact (ssubset_iff_of_subset (subset_univ _)).mpr ⟨0, mem_univ _, by simp⟩

-- The missing origin is witnessed even after replacing the hyperbola by a closed discrete range.
example : ∃ u : ℕ → ℝ × ℝ, range u ⊆ H ∧ IsClosed (range u) ∧ IsDiscrete (range u) ∧
    Tendsto (Prod.fst ∘ u) atTop (𝓝 0) ∧ 0 ∉ Prod.fst '' range u ∧
      closure (Prod.fst '' range u) = insert 0 (Prod.fst '' range u) := by
  apply exists_closed_discrete_witness_of_mem_closure_image continuous_fst
  rw [closed_H.closure_eq, projected_H, closure_compl_singleton]
  simp

-- Finite sets cannot replace countable ones in the criterion: the same projection passes
-- every finite test but fails some countable closed discrete test.
example : (∀ D : Set (ℝ × ℝ), D.Finite → IsClosed (Prod.fst '' D)) ∧
    ∃ D : Set (ℝ × ℝ), D.Countable ∧ IsClosed D ∧ IsDiscrete D ∧ ¬ IsClosed (Prod.fst '' D) := by
  refine ⟨fun D hD ↦ (hD.image Prod.fst).isClosed, ?_⟩
  by_contra! h
  have hclosed := (isClosedMap_iff_countable_closed_discrete continuous_fst).2 h H closed_H
  have he := hclosed.closure_eq
  rw [projected_H, closure_compl_singleton] at he
  have hz : (0 : ℝ) ∈ ({0} : Set ℝ)ᶜ := he ▸ mem_univ 0
  exact hz rfl

-- For a closed map the test works in the forward direction as well, including empty sets.
example {X : Type*} [MetricSpace X] (D : Set X) (hc : D.Countable) (hD : IsClosed D)
    (hd : IsDiscrete D) : IsClosed (id '' D) :=
  (isClosedMap_iff_countable_closed_discrete continuous_id).1 IsClosedMap.id D hc hD hd

end ClosedDiscreteTestsTest
