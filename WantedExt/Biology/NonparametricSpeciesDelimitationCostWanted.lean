/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DelimitedSpeciesTreeCount
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public noncomputable section

namespace WantedExt.Biology.NonparametricSpeciesDelimitationCostWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open WantedExt.Biology.DelimitedSpeciesTreeCountWanted
open scoped BigOperators

attribute [local instance] Classical.propDecidable

def treeClades {α : Type*} [DecidableEq α] : PlaneTree α → Finset (Finset α)
  | .leaf x => {{x}}
  | .node l r => insert (l.leaves.toFinset ∪ r.leaves.toFinset)
      (treeClades l ∪ treeClades r)

/-- The smallest species clade containing the nonempty set `B` of species labels,
provided `B` is contained in the leaves of the species tree and leaf labels are
distinct. -/
def leastContainingClade {β : Type*} [DecidableEq β] (B : Finset β) :
    PlaneTree β → Finset β
  | .leaf x => {x}
  | .node l r => if B ⊆ l.leaves.toFinset then leastContainingClade B l
      else if B ⊆ r.leaves.toFinset then leastContainingClade B r
      else l.leaves.toFinset ∪ r.leaves.toFinset

/-- The LCA map sends a gene leaf to its species and an internal vertex to the
smallest species clade containing both child images, provided every leaf of the
input tree belongs to `X`. -/
def lcaReconciliation {α : Type*} [DecidableEq α] {X : Finset α}
    (D : DelimitedSpeciesTree X) : PlaneTree α → Finset (Finset α)
  | .leaf x => {D.1.part x}
  | .node l r => leastContainingClade
      (lcaReconciliation D l ∪ lcaReconciliation D r) D.2.out.1

def interspecificDuplications {α : Type*} [DecidableEq α]
    (m : PlaneTree α → Finset (Finset α)) : PlaneTree α → ℕ
  | .leaf _ => 0
  | .node l r => interspecificDuplications m l + interspecificDuplications m r +
      if 1 < (m (.node l r)).card ∧
        (m (.node l r) = m l ∨ m (.node l r) = m r) then 1 else 0

def lcaDuplications {α : Type*} [DecidableEq α] {X Y : Finset α}
    (G : RootedBinaryTree Y) (D : DelimitedSpeciesTree X) : ℕ :=
  interspecificDuplications (lcaReconciliation D) G.out.1

def maximalWithinSpecies {α : Type*} [DecidableEq α] (a : Finset α) :
    PlaneTree α → List (PlaneTree α)
  | .leaf x => if x ∈ a then [.leaf x] else []
  | .node l r => if l.leaves.toFinset ∪ r.leaves.toFinset ⊆ a then [.node l r]
      else maximalWithinSpecies a l ++ maximalWithinSpecies a r

def displayedTriplets {α : Type*} [DecidableEq α] (Y : Finset α)
    (clades : Finset (Finset α)) : Finset (Finset α × α) :=
  ((Y.powersetCard 2) ×ˢ Y).filter fun q =>
    q.2 ∉ q.1 ∧ ∃ c ∈ clades, q.1 ⊆ c ∧ q.2 ∉ c

def withinSpeciesTriplets {α : Type*} [DecidableEq α] {Y : Finset α}
    (a : Finset α) (G : RootedBinaryTree Y) : Finset (Finset α × α) :=
  (maximalWithinSpecies a G.out.1).toFinset.biUnion fun t =>
    displayedTriplets t.leaves.toFinset (treeClades t)

def historyTriplets {α : Type*} [DecidableEq α] (Y : Finset α)
    (h : RankedHistory (Fintype.card ↥Y)) : Finset (Finset α × α) :=
  displayedTriplets Y ((partitionsOf h).toFinset.biUnion fun P =>
    P.image fun B => B.image fun i => ((Fintype.equivFin ↥Y).symm i).1)

def pairProbability {α : Type*} [DecidableEq α] {Y Z : Finset α}
    (a : Finset α) (G : RootedBinaryTree Y) (H : RootedBinaryTree Z) : ℝ :=
  ((randomJoining (Fintype.card ↥(Y ∩ a))).prod
    (randomJoining (Fintype.card ↥(Z ∩ a)))).real
    {h | (withinSpeciesTriplets a G ∩ withinSpeciesTriplets a H).card ≤
      (historyTriplets (Y ∩ a) h.1 ∩ historyTriplets (Z ∩ a) h.2).card}

def conflictCost {α : Type*} [DecidableEq α] {X : Finset α} {g : ℕ}
    {samples : Fin g → Finset α} (G : (ℓ : Fin g) → RootedBinaryTree (samples ℓ))
    (D : DelimitedSpeciesTree X) : ℝ :=
  ∑ ℓ : Fin g, (lcaDuplications (G ℓ) D : ℝ)

def structureCost {α : Type*} [DecidableEq α] {X : Finset α} {g : ℕ}
    {samples : Fin g → Finset α} (G : (ℓ : Fin g) → RootedBinaryTree (samples ℓ))
    (D : DelimitedSpeciesTree X) (cutoff : Option (Set.Icc (0 : ℝ) 1)) : ℝ :=
  (1 / (g : ℝ)) * ∑ a ∈ D.1.parts, ∑ ℓ : Fin g, ∑ k : Fin g,
    if ℓ < k then
      let p := pairProbability a (G ℓ) (G k)
      if cutoff.elim True (fun c => p < c.1) then 1 / p - 1 else 0
    else 0

public theorem half_mem_unitInterval : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by
  norm_num [Set.mem_Icc]

/-- **Nonparametric species delimitation cost.** For `g > 0` rooted binary gene trees
on subsets of a finite sample set and a delimited species tree `D`, the cost uses the
convex relative-weight convention `(1 - weight) * C_conf(D) + weight * C_str(D)`,
with `weight ∈ [0,1]` and default `1/2`, giving equal weight to the two components.
Here `C_conf(D) = ∑ ℓ, dup(G_ℓ, D)`, where `dup` is the gene-tree-parsimony
LCA-mapping duplication count: a leaf maps to its species, and an internal gene
vertex maps to the smallest species clade containing its children's images. It is a
duplication when its image equals either child's image; only images containing more
than one species block (interspecific branches) count.
The structure component is `C_str(D) = (1/g) * ∑ a ∑ ℓ < k, (1/π(a,ℓ,k) - 1)`.
Triplets consist of an unordered sister pair and a distinct outgroup displayed inside
a maximal subtree all of whose samples belong to the species. The observed agreement
is the number of triplets shared by the two resulting forests. Its upper-tail probability
is computed using independent neutral, panmictic random-joining histories, with each
locus's own within-species sample set. Finite labels are identified with `Fin` by
`Fintype.equivFin`; tree quotients are read using chosen planar representatives.
All tail probabilities are required to be positive to specify a finite real cost;
zero-probability cases are outside this definition's domain. With no cutoff every
unordered locus pair contributes; a cutoff in `[0,1]` retains exactly the pairs with
`π` strictly below it. Species are the unordered, nonempty partition blocks of `D`,
and each shared rooted triplet is counted once. The heuristic minimization procedure
and qualitative weight and scaling observations are context for this cost definition.

Source: B. C. O'Meara, "New heuristic methods for joint species delimitation and species
 tree inference", Systematic Biology 59 (2010), 59–73, section "Approach 2: nonparametric
 delimitation", https://doi.org/10.1093/sysbio/syp077. -/
public def_wanted nonparametricSpeciesDelimitationCost {α : Type*} [DecidableEq α]
    (X : Finset α) (g : ℕ) (hg : 0 < g) (samples : Fin g → Finset α)
    (hSamples : ∀ ℓ, samples ℓ ⊆ X)
    (G : (ℓ : Fin g) → RootedBinaryTree (samples ℓ)) (D : DelimitedSpeciesTree X)
    (hπ : ∀ a ∈ D.1.parts, ∀ (ℓ k : Fin g), ℓ < k →
      0 < pairProbability a (G ℓ) (G k))
    (weight : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, half_mem_unitInterval⟩)
    (cutoff : Option (Set.Icc (0 : ℝ) 1) := none) :
    {cost : ℝ // cost = (1 - weight.1) * conflictCost G D +
      weight.1 * structureCost G D cutoff}

end WantedExt.Biology.NonparametricSpeciesDelimitationCostWanted
