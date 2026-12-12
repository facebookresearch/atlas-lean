/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.DiscoConsistency

/-!
# Tests for DISCO decomposition and consistency

These tests run DISCO on small gene family trees and instantiate
`WantedExt.Biology.DiscoConsistencyWanted.ae_eventually_astralDisco_quartets_eq` for a two-species
tree, with the overlap retagging `retag` as the rooting-and-tagging map and a constant sample, so all
of its hypotheses are met.

## Main results

* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.outputs_twoCherries_false`,
  `outputs_twoCherries_true` and `outputs_lopsided`: DISCO on a duplicated cherry and on a duplicated
  copy beside a larger clade.
* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.sameUnrooted_retag` and
  `overlapTagged_retag`: overlap retagging keeps the unrooted topology and tags by overlap.
* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.decomposition_retag_lopsided` and
  `ae_eventually_quartets_eq_cherry`: the decomposition and consistency clauses for the instance.

Source: J. Willson, M. S. Roddur, B. Liu, P. Zaharias, and T. Warnow, "DISCO: Species Tree
Inference using Multicopy Gene Family Tree Decomposition", Systematic Biology 71 (2022),
Algorithm 1 and Theorem 1, https://doi.org/10.1093/sysbio/syab070.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.DiscoConsistency

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.DiscoConsistencyWanted

/-- Two copies of a two-species cherry joined by a duplication. -/
def twoCherries : GeneTree 2 :=
  .node true (.node false (.leaf (0, 0)) (.leaf (1, 1)))
    (.node false (.leaf (2, 0)) (.leaf (3, 1)))

/-- With equal species counts and `tie = false`, DISCO keeps the left cherry and detaches the
right one. -/
theorem outputs_twoCherries_false : outputs (fun _ => false) twoCherries =
    [.node false (.leaf (0, 0)) (.leaf (1, 1)), .node false (.leaf (2, 0)) (.leaf (3, 1))] := by
  decide

/-- With `tie = true`, DISCO keeps the right cherry and detaches the left one. -/
theorem outputs_twoCherries_true : outputs (fun _ => true) twoCherries =
    [.node false (.leaf (2, 0)) (.leaf (3, 1)), .node false (.leaf (0, 0)) (.leaf (1, 1))] := by
  decide

/-- A duplicated copy of species `0` beside a clade with both species. -/
def lopsided : GeneTree 2 :=
  .node true (.leaf (0, 0)) (.node false (.leaf (1, 0)) (.leaf (2, 1)))

/-- DISCO keeps the clade with more species and detaches the single copy. -/
theorem outputs_lopsided : outputs (fun _ => false) lopsided =
    [.node false (.leaf (1, 0)) (.leaf (2, 1)), .leaf (0, 0)] := by
  decide

/-- Overlap retagging: keep the topology and tag a vertex as a duplication exactly when the species
sets of its two children overlap. -/
def retag {n : ℕ} : GeneTree n → GeneTree n
  | .leaf a => .leaf a
  | .node _ l r => .node (decide (¬ Disjoint (species l) (species r))) (retag l) (retag r)

theorem leaves_retag {n : ℕ} (g : GeneTree n) : leaves (retag g) = leaves g := by
  induction g with
  | leaf a => rfl
  | node d l r ihl ihr => simp [retag, leaves, ihl, ihr]

theorem labels_retag {n : ℕ} (g : GeneTree n) : labels (retag g) = labels g := by
  simp [labels, leaves_retag]

theorem species_retag {n : ℕ} (g : GeneTree n) : species (retag g) = species g := by
  simp [species, labels_retag]

theorem clusters_retag {n : ℕ} (g : GeneTree n) : clusters (retag g) = clusters g := by
  induction g with
  | leaf a => rfl
  | node d l r ihl ihr =>
    simp only [retag, clusters, ihl, ihr]
    congr 1
    simp [labels, leaves, leaves_retag]

theorem sameUnrooted_retag {n : ℕ} (g : GeneTree n) : SameUnrooted g (retag g) := by
  refine ⟨by rw [leaves_retag], fun a b c d _ => ?_⟩
  simp [DisplaysQuartet, clusters_retag]

theorem overlapTagged_retag {n : ℕ} (g : GeneTree n) : OverlapTagged (retag g) := by
  induction g with
  | leaf a => trivial
  | node d l r ihl ihr => exact ⟨ihl, ihr, by simp [species_retag]⟩

/-- The two-species species tree. -/
def cherry : TaggedTree (Fin 2) := .node false (.leaf 0) (.leaf 1)

theorem isSpeciesTree_cherry : IsSpeciesTree cherry := by
  refine ⟨by decide, by decide, ?_⟩
  simp [cherry, NoDuplications]

/-- A single-copy gene family tree with the species tree's topology. -/
def geneCherry : GeneTree 2 := .node false (.leaf (0, 0)) (.leaf (1, 1))

theorem matchesSpecies_geneCherry : MatchesSpecies geneCherry cherry := by
  refine ⟨?_, by decide, by decide⟩
  unfold SingleCopy
  decide

theorem gdlHistory_geneCherry : GDLHistory cherry geneCherry :=
  .speciation _ _ _ _ (.leaf 0 0) (.leaf 1 1)

theorem retag_geneCherry : retag geneCherry = geneCherry := by decide

/-- The theorem instantiated with overlap retagging and a constant sample of `geneCherry` under the
Dirac measure on `Unit`. -/
theorem instance_holds :
    (∀ g : GeneTree 2, WellFormed g → Decomposition (fun _ => false) (retag g)) ∧
      (∀ i : ℕ, ∀ᵐ ω ∂(Measure.dirac () : Measure Unit),
        OnlyOrthologs (fun _ => false) (retag ((fun _ _ => geneCherry : ℕ → Unit → GeneTree 2) i ω))) ∧
      (∀ᵐ _ω ∂(Measure.dirac () : Measure Unit), ∀ᶠ N in atTop, ∀ estimate,
        AstralRun (fun _ => false) (fun _ => retag geneCherry) N Set.univ estimate →
          quartets estimate = quartets cherry) := by
  have hset : {ω : Unit | MatchesSpecies geneCherry cherry} = Set.univ :=
    Set.eq_univ_of_forall fun _ => matchesSpecies_geneCherry
  refine ae_eventually_astralDisco_quartets_eq 2 cherry isSpeciesTree_cherry retag
    sameUnrooted_retag overlapTagged_retag (fun _ => false) (Measure.dirac ())
    (fun _ _ => geneCherry) (fun _ _ => geneCherry) (fun _ => Eventually.of_forall fun _ => by unfold WellFormed; decide)
    (fun _ => Eventually.of_forall fun _ => gdlHistory_geneCherry)
    (fun _ => Eventually.of_forall fun _ => retag_geneCherry) (fun _ => by simp [hset])
    (fun _ => rfl) ?_ (by simp [hset]) (fun _ _ => Set.univ)
    (fun _ _ _ => ⟨cherry, trivial, isSpeciesTree_cherry, rfl⟩)
  rw [iIndepSet_iff_meas_biInter fun _ => by simp [hset]]
  intro S
  simp [hset]

/-- The decomposition clause on `lopsided`. -/
theorem decomposition_retag_lopsided : Decomposition (fun _ => false) (retag lopsided) :=
  instance_holds.1 lopsided (by unfold WellFormed; decide)

/-- The consistency clause: almost surely, eventually every exact maximizer has the quartets of
`cherry`. -/
theorem ae_eventually_quartets_eq_cherry :
    ∀ᵐ _ω ∂(Measure.dirac () : Measure Unit), ∀ᶠ N in atTop, ∀ estimate,
      AstralRun (fun _ => false) (fun _ => retag geneCherry) N Set.univ estimate →
        quartets estimate = quartets cherry :=
  instance_holds.2.2

end DomainsTest.Biology.Phylogenetics.DiscoConsistency
