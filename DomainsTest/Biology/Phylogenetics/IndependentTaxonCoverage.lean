/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.IndependentTaxonCoverage
import DomainsTest.Biology.PopulationGenetics.TaxonDeletion
import Batteries.Tactic.Lint

/-! # Independent presence of two specified taxa in a four-taxon sample -/

open Finset Domains.Biology.Phylogenetics DomainsTest.Biology.PopulationGenetics.TaxonDeletion

example (G : Finset (Finset (Fin 4))) :
    (∑ Y ∈ univ.filter (({0, 2} : Finset (Fin 4)) ⊆ ·),
      (iidDeletion 4 (1 / 2) (by norm_num) (by norm_num)).prob G Y) = 1 / 4 := by
  rw [(iid_taxon_subset_coverage (p := 1 / 2) (by norm_num) _ (fun _ _ => rfl) G _).1]
  norm_num [Finset.card_pair (show (0 : Fin 4) ≠ 2 by decide)]

#print axioms iid_taxon_subset_coverage

#lint only unusedArguments in Domains.Biology.Phylogenetics.IndependentTaxonCoverage
