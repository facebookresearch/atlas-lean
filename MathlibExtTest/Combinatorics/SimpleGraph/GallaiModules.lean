/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GallaiModules

open SimpleGraph SimpleGraph.ModularDecomposition Finset

-- Replace one endpoint of P₄ by the adjacent twins 0 and 1. The root is prime, not a
-- cograph join/union node. Its only nonsingleton child is a complete (series) node.
private def edge (x y : Fin 5) : Prop := (x = 0 ∧ y = 1) ∨ (x.val < 2 ∧ y = 2) ∨
  (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 4)
private instance : DecidableRel edge := fun x y => inferInstanceAs (Decidable
  ((x = 0 ∧ y = 1) ∨ (x.val < 2 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 4)))
private abbrev blow := SimpleGraph.fromRel edge
private instance : DecidableRel blow.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ (edge x y ∨ edge y x)))
private abbrev twins : Finset (Fin 5) := {0, 1}

example : blocks blow univ = {twins, {2}, {3}, {4}} ∧ blocks blow twins = {{0}, {1}} ∧
    (tree blow 5 univ).card = 7 := by decide +kernel

example : Prime (quotient blow univ) :=
  (primeCheck_spec blow (by decide +kernel : 1 < (univ : Finset (Fin 5)).card)).mp
    (by decide +kernel)

-- The root stores six ordered block edges and the twin node stores two. Only use these
-- stored pairs to answer the query: both twins see 2, but neither sees 3.
example : (table blow univ).card = 6 ∧ (encode blow univ).card = 8 ∧
    decode (encode blow univ) 0 1 = true ∧ decode (encode blow univ) 1 2 = true ∧
    decode (encode blow univ) 0 3 = false := by decide +kernel

example (x y : Fin 5) : decode (encode blow univ) x y = true ↔ blow.Adj x y :=
  decode_spec blow (mem_univ _) (mem_univ _)

-- Every pair in K₃ is an ordinary module, but overlapping pairs are not strong. Taking
-- maximal ordinary modules instead of maximal *strong* ones would not give a partition.
example : moduleCheck (⊤ : SimpleGraph (Fin 3)) univ {0, 1} = true ∧
    strongCheck (⊤ : SimpleGraph (Fin 3)) univ {0, 1} = false ∧
    blocks (⊤ : SimpleGraph (Fin 3)) univ = {{0}, {1}, {2}} ∧
    blocks (⊥ : SimpleGraph (Fin 3)) univ = {{0}, {1}, {2}} := by decide +kernel

-- Restriction to 0,1,4 has one edge component and an isolate: root is parallel; complement
-- has the same children but joins the components. Empty and singleton inputs do not split.
example : blocks blow {0, 1, 4} = {twins, {4}} ∧ table blow {0, 1, 4} = ∅ ∧
    (table blowᶜ {0, 1, 4}).card = 2 ∧ tree blow 1 {2} = {{2}} ∧ tree blow 5 ∅ = ∅ := by
  decide +kernel

-- The edge-only encoding has no isolate labels; the presentation keeps the actual tree.
example : encode (⊥ : SimpleGraph (Fin 3)) ∅ = encode (⊥ : SimpleGraph (Fin 3)) univ ∧
    (presentation (⊥ : SimpleGraph (Fin 3)) ∅).1 = ∅ ∧
    (presentation (⊥ : SimpleGraph (Fin 3)) univ).1 = {univ, {0}, {1}, {2}} := by
  decide +kernel

example {V : Type*} (G : SimpleGraph V) {S : Finset V} (sz : 1 < S.card)
    (A : children G S) (x : A.val) : ((reconstruct G sz) ⟨A,x⟩).val = x.val ∧ Strong G S A.val :=
  ⟨reconstruct_apply G sz A x, ((mem_children_iff G).mp A.prop).2.2.1⟩
