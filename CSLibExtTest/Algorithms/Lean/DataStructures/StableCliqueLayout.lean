/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.StableCliqueLayout
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! Canonical layout obstructions, reusable slots, and a resize that keeps its capacity. -/

namespace Cslib.Algorithms.Lean.StableHashTable.Tests

-- A canonical representation is already impossible with two slots and three keys that
-- can coexist pairwise, even though no admissible state may store the whole triple.
example : ¬ HasStableCliqueLayout (⊤ : SimpleGraph (Fin 3)) 2 2 ∧
    HasStableCliqueLayout (⊤ : SimpleGraph (Fin 3)) 2 3 ∧
    HasStableCliqueLayout (⊤ : SimpleGraph (Fin 3)) 1 1 := by
  exact ⟨fun h => (by decide : ¬ 3 ≤ 2) ((completeGraph_layout_iff 2 2 (by decide)).mp h),
    (completeGraph_layout_iff 2 3 (by decide)).mpr (by decide), one_key_one_slot _⟩

-- On an odd cycle every admissible pair fits by itself, but no globally consistent
-- two-slot choice works. Three slots do suffice without changing the occupancy limit.
example : ¬ HasStableCliqueLayout (SimpleGraph.cycleGraph 5) 2 2 ∧
    HasStableCliqueLayout (SimpleGraph.cycleGraph 5) 2 3 := by
  have h := SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  rw [stableCliqueLayout_iff_colorable _ _ _ (by decide), stableCliqueLayout_iff_colorable _ _ _
    (by decide), ← SimpleGraph.chromaticNumber_le_iff_colorable, ← SimpleGraph.chromaticNumber_le_iff_colorable, h]
  decide

-- With arbitrary natural keys but only opposite-parity pairs admissible, two slots suffice:
-- keys of the same parity never need to coexist. This uses no finiteness of the universe.
private def parityGraph : SimpleGraph ℕ where
  Adj a b := a % 2 ≠ b % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

example : HasStableCliqueLayout parityGraph 2 2 := by
  apply (stableCliqueLayout_iff_colorable _ _ _ (by decide)).mpr
  exact ⟨SimpleGraph.Coloring.mk (fun x : ℕ => (⟨x % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
    (fun {_ _} adj eq => adj (congrArg Fin.val eq))⟩

-- Two states of the same capacity each hold one binding; a resize changes its address.
private def moving (b : Bool) : Table Unit Bool where
  slots := if b then #[none, some ((), true)] else #[some ((), false), none]
  keys_unique := by cases b <;> decide

private def resizeOnly (_ : Bool) (label : Option Unit) (_ : Bool) := label = none

example : (stableHashTable 1 moving resizeOnly).val ∧ resizeOnly false none true ∧
    At (moving false) () false 0 ∧ At (moving true) () true 1 ∧
    ¬ ∃ v, At (moving true) () v 0 := by
  refine ⟨(stableHashTable 1 moving resizeOnly).property.mpr ⟨?_, ?_⟩, rfl,
    ⟨⟨0, by decide⟩, rfl, rfl⟩, ⟨⟨1, by decide⟩, rfl, rfl⟩, ?_⟩
  · intro b
    unfold keyCount
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  · intro s t label edge; cases edge
  · rintro ⟨v, j, hj, h⟩
    have eq : j = (⟨0, by decide⟩ : Fin (moving true).slots.size) := Fin.ext hj
    subst j; cases h

end Cslib.Algorithms.Lean.StableHashTable.Tests
