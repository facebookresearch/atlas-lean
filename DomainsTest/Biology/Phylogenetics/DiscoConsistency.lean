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
`WantedExt.Biology.DiscoConsistencyWanted.ae_eventually_astralDisco_quartets_eq` with the overlap
retagging `retag` as the rooting-and-tagging map and a constant sample of one gene tree, so all of
its hypotheses are met: once for a two-species tree, and once for a four-species caterpillar, whose
quartet set is not empty.

## Main results

* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.outputs_twoCherries_false`,
  `outputs_twoCherries_true` and `outputs_lopsided`: DISCO on a duplicated cherry and on a
  duplicated copy beside a larger clade.
* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.sameUnrooted_retag` and
  `overlapTagged_retag`: overlap retagging keeps the unrooted topology and tags by overlap.
* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.constant_instance`: the theorem for a
  constant sample.
* `DomainsTest.Biology.Phylogenetics.DiscoConsistency.decomposition_retag_lopsided`,
  `ae_eventually_quartets_eq_cherry` and `ae_eventually_quartets_eq_caterpillar`: the
  decomposition and consistency clauses for the two instances.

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

/-- The theorem instantiated with overlap retagging and a constant sample of one gene tree `g`
under the Dirac measure on `Unit`. -/
theorem constant_instance {n : ℕ} {s : TaggedTree (Fin n)} (hs : IsSpeciesTree s)
    {g : GeneTree n} (hwf : WellFormed g) (hm : MatchesSpecies g s) (hh : GDLHistory s g)
    (hr : retag g = g) :
    (∀ g' : GeneTree n, WellFormed g' → Decomposition (fun _ => false) (retag g')) ∧
      (∀ _i : ℕ, ∀ᵐ _ω ∂(Measure.dirac () : Measure Unit),
        OnlyOrthologs (fun _ => false) (retag g)) ∧
      (∀ᵐ _ω ∂(Measure.dirac () : Measure Unit), ∀ᶠ N in atTop, ∀ estimate,
        AstralRun (fun _ => false) (fun _ => retag g) N Set.univ estimate →
          quartets estimate = quartets s) := by
  have hset : {ω : Unit | MatchesSpecies g s} = Set.univ := Set.eq_univ_of_forall fun _ => hm
  refine ae_eventually_astralDisco_quartets_eq n s hs retag sameUnrooted_retag
    overlapTagged_retag (fun _ => false) (Measure.dirac ()) (fun _ _ => g) (fun _ _ => g)
    (fun _ => Eventually.of_forall fun _ => hwf) (fun _ => Eventually.of_forall fun _ => hh)
    (fun _ => Eventually.of_forall fun _ => hr) (fun _ => by simp [hset]) (fun _ => rfl) ?_
    (by simp [hset]) (fun _ _ => Set.univ) (fun _ _ _ => ⟨s, trivial, hs, rfl⟩)
  rw [iIndepSet_iff_meas_biInter fun _ => by simp [hset]]
  intro S
  simp [hset]

/-- The decomposition clause on `lopsided`. -/
theorem decomposition_retag_lopsided : Decomposition (fun _ => false) (retag lopsided) :=
  (constant_instance isSpeciesTree_cherry (by unfold WellFormed; decide)
    matchesSpecies_geneCherry gdlHistory_geneCherry retag_geneCherry).1 lopsided
    (by unfold WellFormed; decide)

/-- The consistency clause for `cherry`. With two species every quartet set is empty, so this
instance only shows that the hypotheses can all be met. -/
theorem ae_eventually_quartets_eq_cherry :
    ∀ᵐ _ω ∂(Measure.dirac () : Measure Unit), ∀ᶠ N in atTop, ∀ estimate,
      AstralRun (fun _ => false) (fun _ => retag geneCherry) N Set.univ estimate →
        quartets estimate = quartets cherry :=
  (constant_instance isSpeciesTree_cherry (by unfold WellFormed; decide)
    matchesSpecies_geneCherry gdlHistory_geneCherry retag_geneCherry).2.2

/-- The four-species caterpillar species tree `(((0, 1), 2), 3)`. -/
def caterpillar : TaggedTree (Fin 4) :=
  .node false (.node false (.node false (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)

theorem isSpeciesTree_caterpillar : IsSpeciesTree caterpillar := by
  refine ⟨by decide, by decide, ?_⟩
  simp [caterpillar, NoDuplications]

/-- The caterpillar displays `01|23`. -/
theorem mem_quartets_caterpillar :
    ((0, 1, 2, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) ∈ quartets caterpillar := by
  rw [quartets, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

/-- The caterpillar does not display `02|13`. -/
theorem not_mem_quartets_caterpillar :
    ((0, 2, 1, 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4) ∉ quartets caterpillar := by
  rw [quartets, Finset.mem_filter]
  decide

/-- A single-copy gene family tree with the caterpillar's topology. -/
def geneCaterpillar : GeneTree 4 :=
  .node false (.node false (.node false (.leaf (0, 0)) (.leaf (1, 1))) (.leaf (2, 2)))
    (.leaf (3, 3))

theorem matchesSpecies_geneCaterpillar : MatchesSpecies geneCaterpillar caterpillar := by
  refine ⟨?_, by decide, rfl⟩
  unfold SingleCopy
  decide

theorem gdlHistory_geneCaterpillar : GDLHistory caterpillar geneCaterpillar :=
  .speciation _ _ _ _ (.speciation _ _ _ _ (.speciation _ _ _ _ (.leaf 0 0) (.leaf 1 1))
    (.leaf 2 2)) (.leaf 3 3)

theorem retag_geneCaterpillar : retag geneCaterpillar = geneCaterpillar := by decide

/-- The consistency clause for the caterpillar: almost surely, eventually every exact maximizer
has the caterpillar's quartets, a nonempty set. -/
theorem ae_eventually_quartets_eq_caterpillar :
    ∀ᵐ _ω ∂(Measure.dirac () : Measure Unit), ∀ᶠ N in atTop, ∀ estimate,
      AstralRun (fun _ => false) (fun _ => retag geneCaterpillar) N Set.univ estimate →
        quartets estimate = quartets caterpillar :=
  (constant_instance isSpeciesTree_caterpillar (by unfold WellFormed; decide)
    matchesSpecies_geneCaterpillar gdlHistory_geneCaterpillar retag_geneCaterpillar).2.2

end DomainsTest.Biology.Phylogenetics.DiscoConsistency
