/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Domains.Biology.PopulationGenetics.RankedGeneTree
public import Mathlib.Data.Fintype.EquivFin

/-! # Proportional priors on species delimitation and species phylogeny -/

@[expose] public section

namespace WantedExt.Biology.ProportionalPriorsWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped Nat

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

/-- A representation of a joint species-delimitation and species-tree model on `s` populations:
a guide tree together with an ancestor-closed set (`AncestorClosed`) of internal clades of a
chosen drawing of it, the internal nodes kept resolved. It keeps its guide tree even when another
guide tree gives the same model. -/
def Representation (s : ℕ) :=
  {r : RootedBinaryTree (Finset.univ : Finset (Fin s)) × Finset (Finset (Fin s)) //
    AncestorClosed r.1.out.1 r.2}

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

/-- The species count of a representation, defined as the number of its retained internal nodes
plus one. -/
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

/-- Prior 0 weights a representation by its compatible labeled-history count;
Prior 1 weights every representation by one. -/
noncomputable def weight (prior : Fin 2) {s : ℕ} (r : Representation s) : ℕ :=
  if prior = 0 then
    (Domains.Biology.PopulationGenetics.RankedGeneTree.rankings _ (speciesTree r).clusters).card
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
representations are unordered rooted binary guide trees together with an ancestor-closed set `U`
of retained internal nodes. Collapsing the other nodes partitions the populations into `|U| + 1`
nonempty, pairwise disjoint species and gives a binary species tree on those groups, each group
labelling exactly one leaf. Prior 0 weights each representation by the number of compatible
labeled histories of that species tree; Prior 1 weights it by one. The representations and both
weighted sample spaces are finite, each total weight is positive, and the probabilities
`P₁, …, Pₛ` of `1, …, s` species sum to one. For `s = 3` both priors give `(1/3, 1/3, 1/3)`;
for `s = 4`, Prior 0 gives `(5/22, 5/22, 6/22, 6/22)` and Prior 1 `(5/21, 5/21, 6/21, 5/21)`;
for `s = 5`, Prior 0 gives `(7/47, 7/47, 9/47, 12/47, 12/47)` and Prior 1
`(7/40, 7/40, 9/40, 10/40, 7/40)`. Under Prior 1, `P₁ = P₂ = Pₛ` for every `s ≥ 3`.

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
