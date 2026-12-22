/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.LocalCompactDefect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

open Set Filter Topology
open LocalCompactDefect

namespace LocalCompactDefectTest

private noncomputable def hole (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma compact_with_limit : IsCompact (insert 0 (range hole)) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

private lemma not_hole : 0 ∉ range hole := by
  rintro ⟨n, e⟩; exact (by dsimp [hole]; positivity : 0 < hole n).ne' e

private lemma closure_holes : closure (range hole) = insert 0 (range hole) := by
  apply Subset.antisymm (closure_minimal (subset_insert ..) compact_with_limit.isClosed)
  apply insert_subset _ subset_closure
  exact mem_closure_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (.of_forall fun n ↦ mem_range_self (f := hole) n)

-- The open part and the singleton are locally compact; their union loses compact
-- neighborhoods exactly at zero, not at the missing positive reciprocals.
example : let U := (insert 0 (range hole))ᶜ
    LocallyCompactSpace U ∧ LocallyCompactSpace ({0} : Set ℝ) ∧
      defect (U ∪ {0}) = {0} ∧ ¬ WeaklyLocallyCompactSpace (U ∪ {0} : Set ℝ) := by
  dsimp only
  let D := range hole
  let U := (insert 0 D)ᶜ
  have hY : U ∪ {0} = Dᶜ := by
    ext x
    change (¬ (x = 0 ∨ x ∈ D)) ∨ x = 0 ↔ x ∉ D
    have h0 : (0 : ℝ) ∉ D := not_hole
    by_cases hx : x = 0
    · subst x; simp [h0]
    · simp [hx]
  have hdef : defect (U ∪ {0}) = {0} := by
    rw [hY, defect_eq, ((countable_range hole).dense_compl ℝ).closure_eq,
      show univ \ Dᶜ = D by ext; simp, closure_holes]
    ext x; change x ∉ D ∧ (x = 0 ∨ x ∈ D) ↔ x = 0
    have h0 : (0 : ℝ) ∉ D := not_hole
    by_cases hx : x = 0
    · subst x; simp [h0]
    · simp [hx]
  refine ⟨compact_with_limit.isClosed.isOpen_compl.locallyCompactSpace,
    isClosed_singleton.locallyCompactSpace, hdef, ?_⟩
  intro h
  have hz : (0 : ℝ) ∈ defect (U ∪ {0}) := hdef.symm ▸ mem_singleton 0
  obtain ⟨x, bad, _⟩ := hz
  exact bad (exists_compact_mem_nhds x)

-- A general dense subspace can have a defect which is not ambient closed.
example : let Q := range ((↑) : ℚ → ℝ)
    defect Q = Q ∧ ¬ IsClosed Q := by
  let Q := range ((↑) : ℚ → ℝ)
  have dq : Dense Q := Rat.denseRange_cast
  have di : Dense Qᶜ := (countable_range ((↑) : ℚ → ℝ)).dense_compl ℝ
  have nclosed : ¬ IsClosed Q := by
    intro h
    have he : Q = univ := h.closure_eq.symm.trans dq.closure_eq
    exact Set.empty_ne_univ (by simpa only [he, compl_univ, closure_empty] using di.closure_eq)
  refine ⟨?_, nclosed⟩
  change defect Q = Q
  rw [defect_eq, dq.closure_eq, show univ \ Q = Qᶜ by ext; simp, di.closure_eq, inter_univ]

end LocalCompactDefectTest
