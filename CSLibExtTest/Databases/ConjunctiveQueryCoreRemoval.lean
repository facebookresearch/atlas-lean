/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConjunctiveQueryCoreRemoval

/-!
# Tests for removing redundant atoms

A run of removals ends in a core whose atoms are atoms of the query and which receives a
homomorphism from the query; a query with two atoms admits at most two removals; and removing
the only atom that contains a head variable is never a removal step.
-/

open Cslib.Databases.ConjunctiveQueries.WithConstants

namespace CSLibExtTest.Databases.ConjunctiveQueryCoreRemoval

example {Sch : Schema} {Q : Query} (hQ : Q.Admissible Sch) (S : Finset (ℕ × List Term))
    (hS : Relation.ReflTransGen (RemovesAtom Q.head) Q.atoms S)
    (hnf : ∀ S', ¬ RemovesAtom Q.head S S') :
    S ⊆ Q.atoms ∧ ∃ h, Hom Q (Query.ofAtoms Q.head S) h := by
  have hC := (removesAtom_isCore hQ).2 S hS hnf
  exact ⟨Query.atoms_ofAtoms Q.head S ▸ hC.2.1, hC.2.2.1⟩

example {Sch : Schema} {Q : Query} (hQ : Q.Admissible Sch) (hsize : Q.size = 2)
    (f : ℕ → Finset (ℕ × List Term)) (h0 : f 0 = Q.atoms) (n : ℕ)
    (hs : ∀ i < n, RemovesAtom Q.head (f i) (f (i + 1))) : n ≤ 2 :=
  hsize ▸ (removesAtom_isCore hQ).1 n f h0 hs

/-- Removing the only atom of `{R(x₀)}` would leave the head variable `x₀` in no atom. -/
example (S' : Finset (ℕ × List Term)) :
    ¬ RemovesAtom [.var 0] {(0, [.var 0])} S' := by
  rintro ⟨a, ha, rfl, hhead, -⟩
  rw [Finset.mem_singleton] at ha
  subst ha
  obtain ⟨b, hb, -⟩ := hhead (.var 0) (List.mem_singleton_self _)
  simp at hb

end CSLibExtTest.Databases.ConjunctiveQueryCoreRemoval
