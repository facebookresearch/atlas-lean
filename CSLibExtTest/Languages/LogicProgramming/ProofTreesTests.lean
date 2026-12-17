/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.ProofTrees

/-!
# Tests for proof trees of ground definite programs

A proof tree of `p` from `p ← q`, `q ←`; the program `r ← r`, from which `r` has no proof tree;
and the infinite program `0 ←`, `n + 2 ← n` over `ℕ`, from which `4` has a proof tree.
-/

namespace CSLibExtTest.Languages.LogicProgramming.ProofTrees

open Cslib.LogicProgramming ProofTree

/-- Three propositional atoms. -/
private inductive Atom
  | p
  | q
  | r

open Atom

/-- The two-clause program `p ← q`, `q ←`. -/
private def twoClause : Set (DefiniteClause Atom) :=
  {⟨p, [q]⟩, ⟨q, []⟩}

/-- The tree with root `p` and one leaf `q` is a proof tree from `p ← q`, `q ←`. -/
example : (node p [node q []]).IsValid twoClause := by
  refine .node (by simp [twoClause, root]) ?_
  intro t ht
  obtain rfl : t = node q [] := by simpa using ht
  exact .node (by simp [twoClause]) (by simp)

/-- So `p` lies in the least Herbrand model of `p ← q`, `q ←`. -/
example : p ∈ leastModel twoClause := by
  refine mem_leastModel_iff_exists_proofTree.mpr ⟨node p [node q []], ?_, rfl⟩
  refine .node (by simp [twoClause, root]) ?_
  intro t ht
  obtain rfl : t = node q [] := by simpa using ht
  exact .node (by simp [twoClause]) (by simp)

/-- The tree with the single vertex `p` is not a proof tree from `p ← q`, `q ←`: `p ←` is not a
clause of the program. -/
example : ¬ (node p []).IsValid twoClause := by
  rw [isValid_node_iff]
  simp [twoClause]

/-- The one-clause program `r ← r`. -/
private def loop : Set (DefiniteClause Atom) :=
  {⟨r, [r]⟩}

/-- No proof tree from `r ← r` has root `r`: the empty interpretation is a model of `r ← r`, so
`r` is not in its least Herbrand model. -/
example : ¬ ∃ t : ProofTree Atom, t.IsValid loop ∧ t.root = r := by
  rw [← mem_leastModel_iff_exists_proofTree]
  intro h
  have hmodel : IsModel loop ∅ := by
    rintro c rfl hb
    simp at hb
  exact (leastModel_characterization loop).2.1.2 hmodel h

/-- The infinite program `0 ←` and `n + 2 ← n` for every `n : ℕ`. -/
private def evens : Set (DefiniteClause ℕ) :=
  {c | c = ⟨0, []⟩ ∨ ∃ n, c = ⟨n + 2, [n]⟩}

/-- The chain `4 — 2 — 0` is a proof tree of `4` from `0 ←`, `n + 2 ← n`, so `4` lies in the least
Herbrand model. -/
example : 4 ∈ leastModel evens := by
  refine mem_leastModel_iff_exists_proofTree.mpr ⟨node 4 [node 2 [node 0 []]], ?_, rfl⟩
  have h0 : (node 0 [] : ProofTree ℕ).IsValid evens := .node (Or.inl rfl) (by simp)
  have h2 : (node 2 [node 0 []] : ProofTree ℕ).IsValid evens := by
    refine .node (Or.inr ⟨0, rfl⟩) ?_
    intro t ht
    obtain rfl : t = node 0 [] := by simpa using ht
    exact h0
  refine .node (Or.inr ⟨2, rfl⟩) ?_
  intro t ht
  obtain rfl : t = node 2 [node 0 []] := by simpa using ht
  exact h2

end CSLibExtTest.Languages.LogicProgramming.ProofTrees
