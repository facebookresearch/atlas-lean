/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Data.Fintype.EquivFin

/-! # Proportional priors on species delimitation and species phylogeny -/

@[expose] public section

namespace WantedExt.Biology.ProportionalPriorsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped Nat

/-- Unordered rooted binary guide trees with each population labeling exactly one leaf. -/
abbrev GuideTree (s : ℕ) := RootedBinaryTree (Finset.univ : Finset (Fin s))

/-- Schröder's guide-tree count, reusing the rooted binary phylogenetic tree count. -/
theorem guideTree_count (s : ℕ) (hs : 3 ≤ s) :
    Nat.card (GuideTree s) = (2 * s - 3)‼ := by
  simpa using nat_card_rootedBinaryTree (Finset.univ : Finset (Fin s))
    ⟨⟨0, by omega⟩, by simp⟩

/-- Internal nodes identified by the sets of populations below them. -/
def internalClades {s : ℕ} : PlaneTree (Fin s) → Finset (Finset (Fin s))
  | .leaf _ => ∅
  | .node l r =>
      insert (l.leaves.toFinset ∪ r.leaves.toFinset) (internalClades l ∪ internalClades r)

/-- The retained internal nodes form an ancestor-closed set; the empty set is allowed. -/
def AncestorClosed {s : ℕ} (t : PlaneTree (Fin s))
    (U : Finset (Finset (Fin s))) : Prop :=
  U ⊆ internalClades t ∧
    ∀ C ∈ U, ∀ A ∈ internalClades t, C ⊆ A → A ∈ U

/-- A representation retains its guide tree even when another guide gives the same model.
The selected drawing only names its internal nodes by clades. -/
def Representation (s : ℕ) :=
  {r : GuideTree s × Finset (Finset (Fin s)) // AncestorClosed r.1.out.1 r.2}

/-- Restrict the guide to retained nodes, replacing every maximal collapsed subtree by
one leaf labeled by its whole population set. Populations are never split. -/
def collapse {s : ℕ} (U : Finset (Finset (Fin s))) :
    PlaneTree (Fin s) → PlaneTree (Finset (Fin s))
  | .leaf i => .leaf {i}
  | .node l r =>
      if l.leaves.toFinset ∪ r.leaves.toFinset ∈ U then
        .node (collapse U l) (collapse U r)
      else .leaf (l.leaves.toFinset ∪ r.leaves.toFinset)

/-- The species tree with merged population groups as leaves. -/
noncomputable def mergedTree {s : ℕ} (r : Representation s) : PlaneTree (Finset (Fin s)) :=
  collapse r.1.2 r.1.1.out.1

/-- The delimited species, each a set of indivisible populations. -/
noncomputable def speciesGroups {s : ℕ} (r : Representation s) : Finset (Finset (Fin s)) :=
  (mergedTree r).leaves.toFinset

/-- The number of delimited species is the number of retained internal nodes plus one. -/
def speciesCount {s : ℕ} (r : Representation s) : ℕ := r.1.2.card + 1

/-- Relabel a grouped topology as a species tree. Zero branch lengths serve only to store
the topology; the priors depend on no branch lengths. -/
def labelSpeciesTree {α : Type*} {n : ℕ} :
    (t : PlaneTree α) → ((a : α) → a ∈ t.leaves → Fin n) → SpeciesTree n
  | .leaf a, f => .leaf (f a (by simp [PlaneTree.leaves]))
  | .node l r, f =>
      .node (labelSpeciesTree l (fun a ha => f a (by simp [PlaneTree.leaves, ha])))
        (labelSpeciesTree r (fun a ha => f a (by simp [PlaneTree.leaves, ha]))) 0

/-- Number the merged groups bijectively for the existing species-tree and history types. -/
noncomputable def speciesTree {s : ℕ} (r : Representation s) :
    SpeciesTree (speciesGroups r).card :=
  labelSpeciesTree (mergedTree r) fun C hC =>
    (speciesGroups r).equivFin ⟨C, by simpa [speciesGroups] using hC⟩

/-- Compatible labeled histories have exactly the clusters of the collapsed species tree.
Each history records mergers from youngest to oldest, hence respects ancestral ages. -/
def CompatibleHistory {n : ℕ} (t : SpeciesTree n) (h : RankedHistory n) : Prop :=
  (partitionsOf h).toFinset.biUnion id = t.clusters

/-- Prior 0 weights a representation by its compatible labeled-history count;
Prior 1 weights every representation by one. -/
noncomputable def weight (prior : Fin 2) {s : ℕ} (r : Representation s) : ℕ :=
  if prior = 0 then
    Nat.card {h : RankedHistory (speciesGroups r).card // CompatibleHistory (speciesTree r) h}
  else 1

/-- Replicating each representation by its weight gives the proportional sample space. -/
def PriorSample (prior : Fin 2) (s : ℕ) := Σ r : Representation s, Fin (weight prior r)

/-- The total representation weight. -/
noncomputable def normalizer (prior : Fin 2) (s : ℕ) : ℕ := Nat.card (PriorSample prior s)

/-- The induced probability of exactly `d` species, normalized over representations. -/
noncomputable def speciesProbability (prior : Fin 2) (s d : ℕ) : ℚ :=
  (Nat.card {x : PriorSample prior s // speciesCount x.1 = d} : ℚ) / normalizer prior s

/-- Species-count probabilities in the order `P₁, …, Pₛ`. -/
noncomputable def probabilityVector (prior : Fin 2) (s : ℕ) : List ℚ :=
  (List.range s).map fun i => speciesProbability prior s (i + 1)

/-- **Yang–Rannala proportional priors.** For `s ≥ 3` indivisible labeled populations,
representations are unordered rooted binary guide trees together with ancestor-closed retained
internal nodes. Collapsing the other nodes partitions the populations into `|U| + 1` species
and gives a binary species tree on those groups. Prior 0 weights each representation by the
number of compatible labeled histories of that species tree; Prior 1 weights it by one.
Both representation spaces are finite with positive total weight. Their species-count
probabilities are the displayed vectors for `s = 3, 4, 5`, and under Prior 1,
`P₁ = P₂ = Pₛ` for every `s ≥ 3`. The finiteness and positivity clauses spell out the finite
proportional normalization in the source, without assuming a deferred prerequisite.

Source: Z. Yang and B. Rannala, "Unguided species delimitation using DNA sequence data from
multiple loci", Molecular Biology and Evolution 31 (2014), 3125–3135, section "Priors on
Species Delimitation and Species Phylogeny", Table 1 and Discussion,
https://doi.org/10.1093/molbev/msu279 (PMCID PMC4245825). -/
public theorem_wanted speciesCount_prior_probabilities :
    (∀ (s : ℕ), 3 ≤ s → ∀ r : Representation s,
      (speciesGroups r).card = speciesCount r ∧
      (speciesGroups r).biUnion id = Finset.univ ∧
      (∀ C ∈ speciesGroups r, C.Nonempty) ∧
      (∀ C ∈ speciesGroups r, ∀ D ∈ speciesGroups r, C ≠ D → Disjoint C D) ∧
      (speciesTree r).shape.leaves =
        (Finset.univ : Finset (Fin (speciesGroups r).card)).val) ∧
    (∀ (s : ℕ), 3 ≤ s →
      Finite (Representation s) ∧
      (∀ prior : Fin 2, Finite (PriorSample prior s) ∧ 0 < normalizer prior s ∧
        (∑ d ∈ Finset.Icc 1 s, speciesProbability prior s d) = 1) ∧
      speciesProbability 1 s 1 = speciesProbability 1 s 2 ∧
      speciesProbability 1 s 2 = speciesProbability 1 s s) ∧
    probabilityVector 0 3 = [1 / 3, 1 / 3, 1 / 3] ∧
    probabilityVector 1 3 = [1 / 3, 1 / 3, 1 / 3] ∧
    probabilityVector 0 4 = [5 / 22, 5 / 22, 6 / 22, 6 / 22] ∧
    probabilityVector 1 4 = [5 / 21, 5 / 21, 6 / 21, 5 / 21] ∧
    probabilityVector 0 5 = [7 / 47, 7 / 47, 9 / 47, 12 / 47, 12 / 47] ∧
    probabilityVector 1 5 = [7 / 40, 7 / 40, 9 / 40, 10 / 40, 7 / 40]

end WantedExt.Biology.ProportionalPriorsWanted
