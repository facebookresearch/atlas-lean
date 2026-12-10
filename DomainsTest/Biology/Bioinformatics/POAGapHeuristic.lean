/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Bioinformatics.POAGapHeuristic

/-!
# Checks for the partial order alignment gap heuristic

The two character nodes in the chain `0 → 1 → 2 → 3` both carry `A`; `3` is the silent sink.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.Bioinformatics.POAGapHeuristic

open Cslib.Bioinformatics.Alignment.POAGapHeuristic
open Domains.Biology.Bioinformatics.POAGapHeuristic Relation

private def chain : POAGraph (Fin 4) Char where
  graph := ⟨fun u v => v.val = u.val + 1⟩
  start := 0
  sink := 3
  label := fun _ => 'A'
  acyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 4).symm)
    unfold Digraph.IsTopologicalOrder
    decide
  start_ne_sink := by decide
  start_no_in := by decide
  sink_no_out := by decide

private def costs : CostParams ℕ := ⟨5, 2, by decide, by decide⟩
private def letters {m : ℕ} (_ : Fin m) : Char := 'A'

private theorem estimate (v : Fin 4) (m i : ℕ) :
    remainingIndels chain m (v, i) = Nat.dist (m - i) (2 - v.val) :=
  chain_minRemainingIndels (n := 2) (Equiv.refl _) rfl (fun _ _ => Iff.rfl) v i m

private def longQuery : AlignPath chain (@letters 3) (0, 0) (chain.sink, 3) :=
  .cons (.matchLetter (v := 1) rfl (by decide) (by decide) rfl) <|
  .cons (.matchLetter (v := 2) rfl (by decide) (by decide) rfl) <|
  .cons (.finish rfl (by decide)) <| .cons (.insertion (by decide)) (.nil (by decide))

private def shortQuery : AlignPath chain (@letters 0) (0, 0) (chain.sink, 0) :=
  .cons (.deletion (v := 1) rfl (by decide) (by decide)) <|
  .cons (.deletion (v := 2) rfl (by decide) (by decide)) <|
  .cons (.finish rfl (by decide)) (.nil (by decide))

example : remainingIndels chain 3 (0, 0) = 1 ∧ longQuery.insertions = 1 ∧
    longQuery.deletions = 0 ∧ remainingGapCost chain 3 costs (0, 0) = longQuery.pathCost costs := by
  simp only [remainingGapCost, estimate]
  decide

example : remainingIndels chain 0 (0, 0) = 2 ∧ shortQuery.insertions = 0 ∧
    shortQuery.deletions = 2 ∧
    remainingGapCost chain 0 costs (0, 0) = shortQuery.pathCost costs := by
  simp only [remainingGapCost, estimate]
  decide

example : remainingIndels chain 3 (chain.sink, 2) = 1 ∧
    remainingGapCost chain 3 costs (chain.sink, 3) = 0 := by simp

example : matchCount longQuery = 2 ∧ matchCount shortQuery = 0 := by decide

example : remainingGapCost chain 3 costs (2, 2) = remainingGapCost chain 3 costs (chain.sink, 2) ∧
    remainingGapCost chain 3 costs (2, 2) = 2 := by
  simp only [remainingGapCost, estimate]
  decide

example : remainingIndels chain 3 (0, 0) ≤ longQuery.indelCount ∧
    remainingGapCost chain 3 costs (0, 0) ≤ longQuery.pathCost costs := admissible costs longQuery

private theorem one_live : ReflTransGen chain.graph.Adj 1 chain.sink :=
  .head (b := (2 : Fin 4)) rfl (.single rfl)

-- A free first match preserves the positive lower bound; an initial insertion pays it off.
example : remainingGapCost chain 3 costs (0, 0) ≤ 0 + remainingGapCost chain 3 costs (1, 1) :=
  consistent costs (Q := @letters 3)
    (AlignStep.matchLetter (v := 1) rfl (by decide) (by decide) rfl) one_live

example : remainingGapCost chain 3 costs (0, 0) =
    editCost costs .insertion + remainingGapCost chain 3 costs (0, 1) := by
  simp only [remainingGapCost, estimate]
  decide

private def prefixA : AlignPath chain (@letters 3) (0, 0) (1, 1) :=
  .cons (.matchLetter (v := 1) rfl (by decide) (by decide) rfl) (.nil (by decide))

example : 2 ∈ bestCaseExits chain (@letters 3) (1, 1) 2 :=
  ⟨by decide, 1, .single (.matchLetter rfl (by decide) (by decide) rfl)⟩

-- Across the single character edge 1 → 2, gaps allow both an earlier and a later exit.
example : ∃ p : AlignPath chain (@letters 3) (0, 0) (2, 1), p.pathCost costs = 2 :=
  extend_deletions costs prefixA (by decide) (k := 1) (.single rfl) (by decide)

example : ∃ p : AlignPath chain (@letters 3) (1, 1) (2, 3), p.pathCost costs = 2 := by
  let p : AlignPath chain (@letters 3) (1, 1) (2, 3) :=
    .cons (.insertion (by decide)) <|
    .cons (.matchLetter (v := 2) rfl (by decide) (by decide) rfl) (.nil (by decide))
  exact ⟨p, rfl⟩

example : ∃ p : AlignPath chain (@letters 3) (0, 0) (1, 3), p.pathCost costs = 4 :=
  extend_insertions costs prefixA (k := 2) (by decide)

-- The optimal cost is one even with a free first match on the other branch.
example : alignmentAStar (Fintype.equivFin (Fin 10 × Fin 3)).symm GreedyExample.graph
    GreedyExample.query GreedyExample.costs = some 1 := by
  obtain ⟨d, result, least⟩ := alignmentAStar_optimal (Fintype.equivFin (Fin 10 × Fin 3)).symm
    GreedyExample.costs GreedyExample.deleteC
  obtain ⟨q, hq⟩ := least.1
  have upper : d ≤ 1 := least.2 ⟨GreedyExample.deleteC, GreedyExample.counterexample.1⟩
  exact (le_antisymm upper (hq ▸ GreedyExample.counterexample.2.1 q)) ▸ result

end DomainsTest.Biology.Bioinformatics.POAGapHeuristic
