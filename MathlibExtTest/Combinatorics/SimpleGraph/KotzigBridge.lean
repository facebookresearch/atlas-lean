/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.KotzigBridge

open SimpleGraph SimpleGraph.Kotzig Finset

-- Two triangles joined at 2--3. No vertex is a leaf, and deleting the matched bridge's
-- endpoints leaves the two disjoint edges 0--1 and 4--5. Neither triangle edge is a bridge
-- in the original graph: checking all the pairs against that graph would reject the proof.
private abbrev barbell : SimpleGraph (Fin 6) := fromRel fun i j =>
  i.val / 3 = j.val / 3 ∨ (i = 2 ∧ j = 3)
private instance : DecidableRel barbell.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ ((i.val / 3 = j.val / 3 ∨ (i = 2 ∧ j = 3)) ∨
    (j.val / 3 = i.val / 3 ∨ (j = 2 ∧ i = 3)))))
private abbrev cert : List (Fin 6 × Fin 6) := [(2, 3), (0, 1), (4, 5)]
private lemma pass : verify barbell univ cert = true := by decide +kernel
example : (∀ v, 2 ≤ barbell.degree v) ∧ bridgeCheck barbell univ 0 1 = false ∧
    verify barbell univ [(3, 2), (5, 4), (1, 0)] = true := by decide +kernel
example : ∃! M : barbell.Subgraph, M.IsPerfectMatching := by
  apply (recognize _).mp; decide +kernel
example (M : barbell.Subgraph) (h : M.IsPerfectMatching) : M.Adj 2 3 ∧ M.Adj 0 1 ∧
    M.Adj 4 5 ∧ ¬M.Adj 1 2 := by
  simp only [certificate_edges barbell pass h]; decide +kernel
-- In P₄ even the middle edge is a bridge, but it is unmatched. Committing to it gives
-- two isolated survivors and cannot certify existence. The two end edges do certify it.
private abbrev path : SimpleGraph (Fin 4) := fromRel fun i j => i.val + 1 = j.val
private instance : DecidableRel path.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
example : bridgeCheck path univ 1 2 = true ∧ verify path univ [(1, 2), (0, 3)] = false ∧
    verify path univ [(0, 1), (2, 3)] = true := by decide +kernel
-- Both a graph with multiple perfect matchings and a graph with no perfect matching fail.
private abbrev square : SimpleGraph (Fin 4) := fromRel fun i j => (i.val + 1) % 4 = j.val
private instance : DecidableRel square.Adj := fun i j => inferInstanceAs
  (Decidable (i ≠ j ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val)))
example : search square 2 univ = false ∧ search (⊤ : SimpleGraph (Fin 3)) 2 univ = false := by
  decide +kernel
example : search (⊥ : SimpleGraph (Fin 0)) 0 univ = true ∧
    verify barbell univ [(2, 3), (0, 1), (0, 1)] = false ∧
    verify barbell univ [(2, 3)] = false := by
  decide +kernel

-- After deleting 2 and 3, the residual certificate uses original vertex names. It
-- certifies this induced subgraph, not the whole barbell.
private abbrev remVerts : Finset (Fin 6) := {0, 1, 4, 5}
private abbrev remPairs : List (Fin 6 × Fin 6) := [(0, 1), (4, 5)]
example : verify barbell remVerts remPairs = true ∧ verify barbell univ remPairs = false := by
  decide +kernel

example {M : (barbell.induce (remVerts : Set (Fin 6))).Subgraph} (hm : M.IsPerfectMatching) :
    M.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ ¬M.Adj ⟨0, by decide⟩ ⟨5, by decide⟩ := by
  have h : verify barbell remVerts remPairs = true := by decide +kernel
  simp only [certificate_edges_induce barbell h hm]; decide +kernel

example (M : {N : barbell.Subgraph // N.IsPerfectMatching}) (c : barbell.ConnectedComponent)
    (x y : c) : ((componentEquiv barbell M) c).val.Adj x y ↔ M.val.Adj x.val y.val :=
  componentEquiv_apply_adj barbell M c x y
