/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TaxonDeletion
public import Mathlib.Probability.Distributions.Exponential

/-!
# Rooted species trees from unrooted weighted gene trees

The observable is the joint distribution of all leaf-to-leaf distances. The branchwise
construction below retains the holding times that the topology-only coalescent integrates out.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.RootedSpeciesTreeIdentifiabilityWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

/-- The full array of leaf-to-leaf distances, with its product Borel measurable space. -/
abbrev GeneDistances (n : ℕ) := Fin n → Fin n → ℝ

/-- Contribution of a segment of weighted length `w` on each active lineage. A lineage
contributes to the path between `a` and `b` exactly when it contains one of them. -/
def addSegments {n : ℕ} (bs : List (Finset (Fin n))) (w : ℝ)
    (d : GeneDistances n) : GeneDistances n :=
  fun a b => d a b + w * (bs.filter fun B => decide (a ∈ B) != decide (b ∈ B)).length

/-- Kingman's coalescent in one population, recording weighted path lengths. `some t` is a
finite branch of remaining length `t`; `none` is the ancestral population, run until only
one lineage remains. The holding time is exponential of rate `bs.length.choose 2`, and the
merged pair is independently uniform. A budget of `n` suffices for any forest of at most `n`
lineages, since each merger removes one lineage. -/
def population {n : ℕ} : ℕ → Option ℝ → ℝ → List (Finset (Fin n)) → GeneDistances n →
    (List (Finset (Fin n)) → GeneDistances n → ℝ≥0∞) → ℝ≥0∞
  | 0, duration, rate, bs, d, k =>
      k bs (addSegments bs (rate * duration.getD 0) d)
  | fuel + 1, duration, rate, bs, d, k =>
      if bs.length ≤ 1 then
        k bs (addSegments bs (rate * duration.getD 0) d)
      else
        ∫⁻ w, match duration with
          | some t =>
              if t ≤ w then k bs (addSegments bs (rate * t) d)
              else
                ∫⁻ p : LineagePair bs.length,
                  let s := p.val.map Fin.valEmbedding
                  population fuel (some (t - w)) rate
                    (mergeBlocks bs (s.min.getD 0) (s.max.getD 0))
                    (addSegments bs (rate * w) d) k
                  ∂uniformOn Set.univ
          | none =>
              ∫⁻ p : LineagePair bs.length,
                let s := p.val.map Fin.valEmbedding
                population fuel none rate
                  (mergeBlocks bs (s.min.getD 0) (s.max.getD 0))
                  (addSegments bs (rate * w) d) k
                ∂uniformOn Set.univ
          ∂expMeasure (bs.length.choose 2 : ℕ)

/-- The law of the forest leaving a species-tree branch, in continuation form. `pendant i`
is the coalescent length of the edge incident to leaf `i`. Rates are indexed by descendant
clades, which uniquely index branches on an admissible tree. Daughter populations evolve
independently. Internal branch lengths are those of the existing `SpeciesTree`. -/
def weightedExit {n : ℕ} (pendant : Fin n → ℝ) (rates : Finset (Fin n) → ℝ) :
    SpeciesTree n → (List (Finset (Fin n)) → GeneDistances n → ℝ≥0∞) → ℝ≥0∞
  | .leaf i, k => k [{i}] (addSegments [{i}] (rates {i} * pendant i) 0)
  | .node l r t, k =>
      weightedExit pendant rates l fun bl dl =>
        weightedExit pendant rates r fun br dr =>
          population n (some t) (rates (l.taxa ∪ r.taxa)) (bl ++ br) (dl + dr) k

/-- Probability of a joint metric event under the weighted multispecies coalescent, sampling
one gene per species. The root population has rate `rates T.taxa` and unlimited duration;
the unused length stored at the species-tree root is ignored. No gene root is observed. -/
def weightedGeneProb {n : ℕ} (T : SpeciesTree n) (pendant : Fin n → ℝ)
    (rates : Finset (Fin n) → ℝ) (E : Set (GeneDistances n)) : ℝ≥0∞ := by
  classical
  exact match T with
    | .leaf i => if addSegments [{i}] (rates {i} * pendant i) 0 ∈ E then 1 else 0
    | .node l r _ =>
        weightedExit pendant rates l fun bl dl =>
          weightedExit pendant rates r fun br dr =>
            population n none (rates T.taxa) (bl ++ br) (dl + dr)
              (fun _ d => if d ∈ E then 1 else 0)

/-- **Rooted species-tree identifiability from unrooted weighted gene trees.** For `n ≥ 3`,
two binary species phylogenies with positive finite edge lengths and arbitrary positive
finite edge mutation rates have the same rooted topology if their weighted multispecies
coalescents give the same joint law of all leaf distances. Rooted topology is recorded by
`SpeciesTree.clusters`, so exchanging the order of daughter populations is immaterial.

`Admissible` requires each label exactly once and positive non-root internal lengths;
`hpendant₁` and `hpendant₂` supply positive pendant lengths omitted by `SpeciesTree`.
Real-valued lengths and rates are finite. Rates may vary independently among branches;
the full clade indexes a positive rate for the ancestral population above the root.
The coalescent is the branchwise exponential/uniform-merger construction of Appendix A,
with mutation rates measured per coalescent time unit. There is no molecular-clock hypothesis.

Source: G. Dasarathy, E. Mossel, R. Nowak and S. Roch, "Coalescent-based species tree
estimation: a stochastic Farris transform" (2017), Theorem 3 and Definition 1,
https://doi.org/10.48550/arXiv.1707.04300; published in Journal of Mathematical Biology (2022),
https://doi.org/10.1007/s00285-022-01731-5. -/
public theorem_wanted clusters_eq_of_weightedGeneProb_eq {n : ℕ} (hn : 3 ≤ n)
    (T₁ T₂ : SpeciesTree n) (hT₁ : Admissible T₁) (hT₂ : Admissible T₂)
    (pendant₁ pendant₂ : Fin n → ℝ)
    (hpendant₁ : ∀ i, 0 < pendant₁ i) (hpendant₂ : ∀ i, 0 < pendant₂ i)
    (rates₁ rates₂ : Finset (Fin n) → ℝ)
    (hrates₁ : ∀ C ∈ T₁.clusters, 0 < rates₁ C)
    (hrates₂ : ∀ C ∈ T₂.clusters, 0 < rates₂ C)
    (hLaw : ∀ E : Set (GeneDistances n), MeasurableSet E →
      weightedGeneProb T₁ pendant₁ rates₁ E = weightedGeneProb T₂ pendant₂ rates₂ E) :
    T₁.clusters = T₂.clusters

end WantedExt.Biology.RootedSpeciesTreeIdentifiabilityWanted
