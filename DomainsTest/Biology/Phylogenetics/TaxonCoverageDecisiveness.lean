/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness

/-! # Tests for the phylogenetic decisiveness of taxon coverage

* On five taxa, the four loci that each leave out one taxon other than `0` cover every set of four
  taxa containing `0`, so they are decisive for all trees (`isDecisive_of_forall_subset`), and so
  decisive for every tree.
* On four taxa, the four loci of three taxa cover every triple but are not decisive for all trees:
  none meets all four blocks of the partition into singletons
  (`exists_inter_nonempty_of_isDecisive`).
* On five taxa, no two loci of four taxa are decisive for all trees, as $4 \cdot 2 < \binom{5}{3}$
  (`choose_three_le_sum_of_isDecisive`).
* A pattern decisive for all trees on four taxa covers every triple (`exists_subset_of_isDecisive`).
-/

namespace DomainsTest.Biology.Phylogenetics.TaxonCoverageDecisiveness

open Finset
open Domains.Biology.Phylogenetics.TaxonCoverageDecisiveness

-- The loci on five taxa that leave out one taxon other than `0`.
private def leaveOut : Fin 4 → Finset (Fin 5) := fun i => univ.erase i.succ

attribute [local instance high] Finset.decidableDforallFinset in
private theorem leaveOut_covers :
    ∀ q : Finset (Fin 5), q.card = 4 → (0 : Fin 5) ∈ q → ∃ j, q ⊆ leaveOut j := by
  unfold leaveOut
  decide

example : IsDecisive leaveOut :=
  isDecisive_of_forall_subset (by simp) 0 leaveOut_covers

example : ∀ T, IsDecisiveFor leaveOut T :=
  (isDecisive_iff_forall_isDecisiveFor leaveOut).1
    (isDecisive_of_forall_subset (by simp) 0 leaveOut_covers)

-- The loci of three taxa on four taxa.
private def triples : Fin 4 → Finset (Fin 4) := fun i => univ.erase i

example : ∀ t : Finset (Fin 4), t.card = 3 → ∃ j, t ⊆ triples j := by
  unfold triples
  decide

example : ¬ IsDecisive triples := by
  intro h
  obtain ⟨j, h0, h1, h2, h3⟩ := exists_inter_nonempty_of_isDecisive h (A := {0}) (B := {1})
    (C := {2}) (D := {3}) (by simp) (by simp) (by simp) (by simp) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert h0 h1 h2 h3
  unfold triples
  revert j
  decide

example (Y : Fin 2 → Finset (Fin 5)) (hY : ∀ j, (Y j).card = 4) : ¬ IsDecisive Y := by
  intro h
  have := (choose_three_le_sum_of_isDecisive (by simp) h).2.2 hY
  simp only [Fintype.card_fin] at this
  exact absurd this (by decide)

example (Y : Fin 3 → Finset (Fin 4)) (h : IsDecisive Y) : ∃ j, ({0, 1, 2} : Finset (Fin 4)) ⊆ Y j :=
  exists_subset_of_isDecisive (by simp) h (by decide)

end DomainsTest.Biology.Phylogenetics.TaxonCoverageDecisiveness
