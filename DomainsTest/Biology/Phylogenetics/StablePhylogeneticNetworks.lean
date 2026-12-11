/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.StablePhylogeneticNetworks
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open DAGUnfolding StablePhylogenetics

-- The two reticulations in the four-taxon drawing are exactly those immediately above b and c.
example : ∀ t : Fin 7, fourTaxonNetwork.HasTerminal t ↔ t = 4 ∨ t = 5 := by
  have empty (t : Fin 7) : ¬Nonempty (fourTaxonNetwork.stack t) := by rintro ⟨h⟩; cases h
  simp only [Network.HasTerminal, empty, false_or]
  decide

-- Two different tree vertices feed exactly the same two reticulations. This is a compressed
-- binary network but is unstable: its path tree repeats the same labelled cherry at both forks.
private def twinForks : Network (Fin 5) Bool :=
  Network.flat {
    label := ![none, none, none, some false, some true]
    next := ![{1, 2}, {3, 4}, {3, 4}, 0, 0]
    wf := by
      apply Subrelation.wf _ (measure (fun i : Fin 5 => 5 - i.val)).wf
      intro a b
      exact (by decide : ∀ a b : Fin 5,
        a ∈ (![{1, 2}, {3, 4}, {3, 4}, 0, 0] b : Multiset (Fin 5)) →
        5 - a.val < 5 - b.val) a b } 0

example : twinForks.Compressed ∧ ¬twinForks.Stable := by
  refine ⟨fun _ => ⟨PEmpty.elim⟩, ?_⟩
  have rooted : twinForks.Rooted := by
    intro v
    have p : Relation.ReflTransGen (fun a b => b ∈ twinForks.dag.next a) twinForks.root 1 :=
      .single (by decide)
    fin_cases v
    · exact .refl
    · exact p
    · exact .single (by decide)
    · exact p.tail (by decide)
    · exact p.tail (by decide)
  intro hs
  have irr := ((twinForks.stable_iff_compressed_irreducible rooted).1 hs).2
  have eqv : twinForks.dag.unfold 1 = twinForks.dag.unfold 2 :=
    (twinForks.dag.unfold_eq_iff 1 2).2 ⟨rfl, rfl⟩
  have iso := (Shape.isomorphic_iff_normalize_eq ..).2 (congrArg Shape.normalize eqv)
  exact (by decide : (1 : Fin 5) ≠ 2) (irr 1 2 (by decide) (by decide) iso)
