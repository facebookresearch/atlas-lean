/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyCompleteness
import Mathlib.Data.Fin.Rev

/-!
# Tests for finite completeness of inclusion dependencies

The premises copy two ordered columns through three relations. Any common reordering is
valid, but reversing only the target columns is not. Empty projections still test existence
of a target row. A singleton value domain cannot separate two columns.
-/

namespace Cslib.Databases.InclusionDependencyCompletenessTests

private abbrev schema : RelationalSchema where
  Name := Fin 3
  Attr _ := Fin 2

private def copyCols (a b : Fin 3) : IND schema := ⟨a, b, 2, .refl _, .refl _⟩

private def premises : Set (IND schema) := {copyCols 0 1, copyCols 1 2}

private theorem chain : IND.Derives premises (copyCols 0 2) := by
  exact (IND.Derives.hyp (d := copyCols 0 1) (by simp [premises])).trans
    (IND.Derives.hyp (d := copyCols 1 2) (by simp [premises]))

-- Compose, then reverse both lists; neither ordering requires the columns to be increasing.
example : IND.Derives premises ((copyCols 0 2).reindex Fin.revPerm.toEmbedding) :=
  chain.reindex _

private def emptyCols : Fin 0 ↪ Fin 2 := Function.Embedding.ofIsEmpty

-- Derive the arity-zero consequence from finite-instance semantics, not as a premise.
example : IND.Derives premises ((copyCols 0 2).reindex emptyCols) := by
  apply IND.derives_of_finitelyImplies (V := ℕ) ⟨Equiv.refl _⟩
  intro I _ h
  apply IND.holdsIn_reindex
  exact chain.sound I fun f hf => h _ ⟨f, hf, rfl⟩

-- No calculus of valid inclusions can reverse just one side of the matching pairs.
example : ¬ IND.Derives premises (IND.mk 0 2 2 (.refl _) Fin.revPerm.toEmbedding) := by
  intro h
  let I : schema.Instance ℕ := fun _ => {fun a => a.val}
  have hF : ∀ f ∈ premises, f.HoldsIn I := by
    intro f hf
    rcases hf with rfl | hf
    · exact fun _ ht => ht
    · obtain rfl : f = copyCols 1 2 := hf
      exact fun _ ht => ht
  obtain ⟨_, ht, hcol⟩ := (IND.holdsIn_iff_exists_row _ _).1 (h.sound I hF) _ rfl
  obtain rfl := ht
  exact (by decide : (0 : ℕ) ≠ 1) (hcol 0)

-- A true source with an empty target refutes the empty projection even with no attributes read.
example : ¬ IND.Derives ∅ ((copyCols 0 2).reindex emptyCols) := by
  intro h
  let I : schema.Instance ℕ := fun R => if R = 0 then {fun _ => 0} else ∅
  have he := (IND.holdsIn_reindex_zero_iff _ _ I).1 (h.sound I (by simp))
  have hs : (I 0).Nonempty := by simp [I]
  have ht : ¬ (I 2).Nonempty := by simp [I]
  exact ht (he hs)

-- With only one value every unary column includes every other column of the same relation.
-- This extra semantic consequence is not a derivation over the empty premise set.
private def firstCol : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
private def lastCol : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
private abbrev crossCol : IND schema := ⟨0, 0, 1, firstCol, lastCol⟩

example : Dependency.FinitelyImplies Unit ∅ (.inclusion crossCol) := by
  intro I _ _
  exact (IND.holdsIn_iff_exists_row _ _).2 fun t ht =>
    ⟨t, ht, fun _ => Subsingleton.elim _ _⟩

example : ¬ IND.Derives ∅ crossCol := by
  intro h
  let I : schema.Instance ℕ := fun _ => {fun i => i.val}
  obtain ⟨_, ht, hcol⟩ := (IND.holdsIn_iff_exists_row _ _).1 (h.sound I (by simp)) _ rfl
  obtain rfl := ht
  exact (by decide : (0 : ℕ) ≠ 1) (hcol 0)

-- The inclusion conjunct of `finitelyImplies_iff_implies_fd_ind` turns the finite consequence
-- into an unrestricted one over `ℕ`.
example : Dependency.Implies ℕ (Dependency.inclusion '' premises)
    (.inclusion (copyCols 0 2)) := by
  refine ((finitelyImplies_iff_implies_fd_ind schema ℕ ⟨Equiv.refl _⟩).2 _ _ ?_).1 ?_
  · rintro _ ⟨d, -, rfl⟩
    exact ⟨d, rfl⟩
  · intro I _ h
    exact chain.sound I fun f hf => h _ ⟨f, hf, rfl⟩

-- The purity hypothesis cannot be dropped: the mixed set `{A → B, R[A] ⊆ R[B]}` of Theorem
-- 9.2.2 finitely implies `R[B] ⊆ R[A]` over `ℕ` but does not imply it without restriction.
example : ¬ (Dependency.FinitelyImplies ℕ FiniteImplication.deps
      (.inclusion FiniteImplication.indBA) ↔
    Dependency.Implies ℕ FiniteImplication.deps (.inclusion FiniteImplication.indBA)) :=
  fun h => FiniteImplication.not_implies_indBA (h.1 (FiniteImplication.finitelyImplies_indBA ℕ))

end Cslib.Databases.InclusionDependencyCompletenessTests
