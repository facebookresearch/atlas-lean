/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.ArensSubspaces
import Mathlib.Tactic

open Arens Set Topology TopologicalSpace

namespace ArensTest

attribute [local instance] Arens.topology
local notation "S₂" => Option (ℕ × Option ℕ)
local notation "apex" => (none : S₂)
local notation "mid" => fun i : ℕ ↦ (some (i, none) : S₂)
local notation "leaf" => fun i k : ℕ ↦ (some (i, some k) : S₂)

-- In the whole space, all the row centers but not the apex appear on the first round.
example : let L := range (fun z : ℕ × ℕ ↦ leaf z.1 z.2)
    seqClosure L = {apex}ᶜ ∧ closure L = univ := by
  let L := range (fun z : ℕ × ℕ ↦ leaf z.1 z.2)
  have hL (i : ℕ) : (leaf i ⁻¹' L).Infinite := by
    have he : leaf i ⁻¹' L = univ := eq_univ_of_forall fun k ↦ ⟨(i,k), rfl⟩
    rw [he]; exact infinite_univ
  have h := leaves_require_two_rounds
  constructor
  · ext z; rcases z with _ | ⟨i, _ | k⟩
    · exact iff_of_false h.2 (by simp)
    · exact iff_of_true (((sequential_membership L).2.1 i).mpr (.inr (hL i))) (by simp)
    · exact iff_of_true (subset_seqClosure (show leaf i k ∈ L from ⟨(i,k), rfl⟩)) (by simp)
  · apply eq_univ_of_forall; rintro (_ | ⟨i, _ | k⟩)
    · exact h.1
    · exact seqClosure_subset_closure (((sequential_membership L).2.1 i).mpr (.inr (hL i)))
    · exact subset_closure (show leaf i k ∈ L from ⟨(i,k), rfl⟩)

-- Delete all row centers, retaining their leaves and the apex. This subspace is not sequential.
example : ¬ SequentialSpace ↥((range mid)ᶜ) := by
  intro h
  have hf := (sequential_subspace_iff _).mp h (by simp : apex ∈ (range mid)ᶜ)
  have he (i : ℕ) : leaf i ⁻¹' (range mid)ᶜ = univ := eq_univ_of_forall fun k ↦ by simp
  simp [he, infinite_univ] at hf

-- Delete only the first center. There are still infinitely many full rows, so the subspace
-- is sequential but remains non-Fréchet. This tests finiteness rather than emptiness.
example : let T := ({mid 0}ᶜ : Set S₂)
    SequentialSpace T ∧ ¬ FrechetUrysohnSpace T := by
  let T := ({mid 0}ᶜ : Set S₂)
  have he (i : ℕ) : leaf i ⁻¹' T = univ := eq_univ_of_forall fun k ↦ by simp [T]
  constructor
  · apply (sequential_subspace_iff _).mpr; intro _
    exact (finite_singleton 0).subset fun i hi ↦ by simpa [T] using hi.2
  · intro h; have hf := (frechet_subspace_iff _).mp h (by simp [T] : apex ∈ T)
    apply infinite_univ (α := ℕ); apply hf.subset
    intro i _; change (leaf i ⁻¹' T).Infinite; rw [he]; exact infinite_univ

-- Removing the apex instead leaves a Fréchet space, even if every row is infinite.
example : FrechetUrysohnSpace ↥({apex}ᶜ : Set S₂) := (frechet_subspace_iff _).mpr (by simp)

-- A transversal meets every row, but a single retained leaf per row cannot force any center.
example : let T := insert apex (range (fun i ↦ leaf i i))
    FrechetUrysohnSpace T := by
  let T := insert apex (range (fun i ↦ leaf i i))
  apply (frechet_subspace_iff T).mpr; intro _
  apply finite_empty.subset; intro i hi
  apply False.elim; apply hi
  apply (finite_singleton i).subset; intro k hk
  rcases hk with eq | ⟨n, he⟩
  · cases eq
  · have hp := Option.some.inj he
    have h₁ := congrArg Prod.fst hp
    have h₂ := Option.some.inj (congrArg Prod.snd hp)
    exact h₂.symm.trans h₁

end ArensTest
