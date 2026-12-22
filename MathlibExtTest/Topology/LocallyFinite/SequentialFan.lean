/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.LocallyFinite.SequentialFan
import Mathlib.Tactic

open Set Filter Topology FiniteFamilyTest

namespace FiniteFamilyTestTest

-- Covers by nonempty sets in the book's sequentially compact case; coverage isn't needed.
example {X ι : Type*} [TopologicalSpace X] [SeqCompactSpace X] {A : ι → Set X}
    (hl : LocallyFinite A) (hn : ∀ i, (A i).Nonempty) : Finite ι := by
  apply Finite.of_finite_univ
  simpa [hn] using finite_hits (CountablyCompactSpace.isCountablyCompact_univ (E := X)) hl

-- An indexed family can have infinitely many empty terms, even over a compact space.
example : LocallyFinite (fun _ : ℕ ↦ (∅ : Set Unit)) := fun _ ↦ ⟨univ, univ_mem, by simp⟩

attribute [local instance] fanTopology

private abbrev row (i : ℕ) := range (fun k : ℕ ↦ some (i, k))

-- The common tip cannot be discarded from the compactness test, even for a single row.
example (i : ℕ) : IsCompact (insert none (row i)) ∧ ¬ IsCompact (row i) := by
  constructor
  · apply (fan_compact_iff _).mpr
    refine ⟨(finite_singleton i).subset ?_, fun h ↦ (h (mem_insert ..)).elim⟩
    rintro j ⟨_, ⟨k, rfl⟩, he | ⟨l, e⟩⟩
    · cases he
    · exact (congrArg Prod.fst (Option.some.inj e)).symm
  · intro h
    have finite := ((fan_compact_iff _).mp h).2 (by simp [row])
    have inj : Function.Injective (fun k : ℕ ↦ some (i, k)) := fun _ _ e ↦
      congrArg Prod.snd (Option.some.inj e)
    exact (infinite_range_of_injective inj).not_finite finite

-- The first-countability assumption cannot be replaced by Fréchet–Urysohn, even with Hausdorffness.
example : T2Space (Option (ℕ × ℕ)) ∧ FrechetUrysohnSpace (Option (ℕ × ℕ)) ∧
    ¬ FirstCountableTopology (Option (ℕ × ℕ)) := by
  refine ⟨fan_separation.1, fan_separation.2, fun h ↦ ?_⟩
  obtain ⟨U, hu, fin⟩ := ((locallyFinite_iff row).mpr fan_rows.1) none
  exact fan_rows.2 U hu fin

-- A convergent sequence cannot visit infinitely many rows, although every tip neighborhood does.
example {u : ℕ → Option (ℕ × ℕ)} {x} (hu : Tendsto u atTop (𝓝 x)) :
    {i | (row i ∩ range u).Nonempty}.Finite := by
  apply ((fan_compact_iff _).mp hu.isCompact_insert_range).1.subset
  rintro i ⟨z, hz, hr⟩; exact ⟨z, hz, Or.inr hr⟩

end FiniteFamilyTestTest
