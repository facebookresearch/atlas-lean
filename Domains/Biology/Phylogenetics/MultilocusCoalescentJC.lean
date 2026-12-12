/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.StochasticFarris
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Probability.Distributions.Exponential

/-!
# Multilocus coalescent observations with branch-specific mutation rates

The species topology is the multispecies-coalescent tree, supplemented by terminal times and
one mutation rate per clade. Gene branches accumulate expected substitutions through each
population. Conditional on the one gene tree drawn for a locus, all sites have independent
Jukes–Cantor histories, each with a uniform root state. Loci have independent genealogies.

Source: Dasarathy, Mossel, Nowak and Roch, arXiv:1707.04300v1, Definitions 1 and 3, §1.1,
and the algorithms for multispecies coalescence and Jukes–Cantor evolution in §4.1.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
open MathlibExt.Biology.Phylogenetics.JukesCantor
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.StochasticFarris

/-- Species phylogeny carrying the branch lengths and mutation rates used by the observation
law. Terminal times supplement the existing `SpeciesTree`. A branch is keyed by its descendant
leaf set, and the mutation rate of the root population is the rate at the full leaf set. -/
structure SpeciesPhylogeny (n : ℕ) where
  /-- The rooted binary topology and coalescent branch lengths. -/
  tree : SpeciesTree n
  /-- The sampled species' terminal branch lengths in coalescent units. -/
  terminalTime : Fin n → ℝ
  /-- Expected substitutions per coalescent time unit in each population. -/
  mutationRate : Finset (Fin n) → ℝ

/-- The list of species labels drawn at the leaves; repetitions remain visible. -/
def leafLabels {n : ℕ} : SpeciesTree n → List (Fin n)
  | .leaf i => [i]
  | .node l r _ => leafLabels l ++ leafLabels r

/-- Interval bounds on the rates, terminal times, and internal times. The root population
has no finite upper endpoint, so the fictitious branch length stored at the root is ignored. -/
def SpeciesPhylogeny.Admissible {n : ℕ} (S : SpeciesPhylogeny n)
    (μmin μmax fLeaf gLeaf f g : ℝ) : Prop :=
  let rec bounded : SpeciesTree n → Prop
    | .leaf i => S.terminalTime i ∈ Set.Ioo fLeaf gLeaf
    | .node l r t => t ∈ Set.Ioo f g ∧ bounded l ∧ bounded r
  (∀ i : Fin n, (leafLabels S.tree).count i = 1) ∧
    (∀ s ∈ S.tree.clusters, S.mutationRate s ∈ Set.Ioo μmin μmax) ∧
    match S.tree with
    | .leaf i => S.terminalTime i ∈ Set.Ioo fLeaf gLeaf
    | .node l r _ => bounded l ∧ bounded r

/-- The expected substitutions from the species root to each leaf, summing the weighted
population lengths on its ancestral path. -/
def SpeciesPhylogeny.heights {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) : ℝ :=
  let rec through : SpeciesTree n → ℝ
    | .leaf i => if i = x then S.terminalTime i * S.mutationRate {i} else 0
    | t@(.node l r time) =>
      (if x ∈ t.taxa then time * S.mutationRate t.taxa else 0) + through l + through r
  match S.tree with
  | .leaf _ => 0
  | .node l r _ => through l + through r

/-- Gene tree whose incoming edges have lengths in expected substitutions. While the tree is
in a forest, its root edge is extended up to the population time currently reached. -/
inductive GeneTree (n : ℕ) where
  /-- A sampled gene and its current incoming edge length. -/
  | leaf : Fin n → ℝ → GeneTree n
  /-- A coalescence with two descendants and its current incoming edge length. -/
  | node : GeneTree n → GeneTree n → ℝ → GeneTree n

/-- Advance the root-edge length by the elapsed, mutation-rate-weighted time. -/
def GeneTree.elongate {n : ℕ} (δ : ℝ) : GeneTree n → GeneTree n
  | .leaf i t => .leaf i (t + δ)
  | .node l r t => .node l r (t + δ)

/-- All unordered pairs of distinct roots, represented with increasing indices. -/
def rootPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  univ.filter fun p => p.1 < p.2

/-- Coalesce the indexed pair at the current time. Keep unchanged the other extended trees
and add the new tree with a zero-length root edge. -/
def coalesce {n : ℕ} (forest : List (GeneTree n)) (p : Fin forest.length × Fin forest.length) :
    List (GeneTree n) :=
  .node (forest.get p.1) (forest.get p.2) 0 ::
    ((forest.zipIdx).filter fun entry => entry.2 != p.1.val && entry.2 != p.2.val).map Prod.fst

/-- Expectation of a continuation after one population. `endTime = none` denotes the infinite
root population. At `r` roots, draw an exponential clock of rate `r choose 2` and a uniform
unordered pair. If the clock reaches a finite boundary, advance without a merger; otherwise
advance all root edges and merge that pair. Each merger decreases the number of roots, so a
fuel of the number of sampled species is sufficient in the species-tree recursion. -/
def withinPopulation {n : ℕ} (rate : ℝ) (finish : List (GeneTree n) → ℝ) :
    ℕ → Option ℝ → List (GeneTree n) → ℝ
  | 0, _, forest => finish forest
  | fuel + 1, endTime, forest =>
    if forest.length ≤ 1 then
      finish <| match endTime with
        | none => forest
        | some t => forest.map (GeneTree.elongate (rate * t))
    else
      ∫ t : ℝ,
        match endTime with
        | some remaining =>
          if remaining ≤ t then finish (forest.map (GeneTree.elongate (rate * remaining)))
          else
            let advanced := forest.map (GeneTree.elongate (rate * t))
            (∑ p ∈ rootPairs advanced.length,
              withinPopulation rate finish fuel (some (remaining - t)) (coalesce advanced p)) /
              (rootPairs advanced.length).card
        | none =>
          let advanced := forest.map (GeneTree.elongate (rate * t))
          (∑ p ∈ rootPairs advanced.length,
            withinPopulation rate finish fuel none (coalesce advanced p)) /
            (rootPairs advanced.length).card
      ∂expMeasure (forest.length.choose 2 : ℝ)

/-- Expectation of the continuation on the gene forest leaving a subtree. The descendants
are sampled independently, by nested integration, before they share their parent population. -/
def SpeciesPhylogeny.exitExpectation {n : ℕ} (S : SpeciesPhylogeny n) :
    SpeciesTree n → (List (GeneTree n) → ℝ) → ℝ
  | .leaf i, finish => finish [.leaf i (S.terminalTime i * S.mutationRate {i})]
  | t@(.node l r time), finish =>
    S.exitExpectation l fun left => S.exitExpectation r fun right =>
      withinPopulation (S.mutationRate t.taxa) finish n (some time) (left ++ right)

/-- Expectation over the mutation-weighted gene tree at one locus. The infinite root
population merges all remaining roots and the fictitious top edge is discarded by the
site likelihood. `0` is the fallback if a forest with more than one root is returned. -/
def SpeciesPhylogeny.geneExpectation {n : ℕ} (S : SpeciesPhylogeny n)
    (test : GeneTree n → ℝ) : ℝ :=
  match S.tree with
  | .leaf i => test (.leaf i 0)
  | .node l r _ => S.exitExpectation l fun left => S.exitExpectation r fun right =>
      withinPopulation (S.mutationRate univ)
        (fun fs => match fs with | [g] => test g | _ => 0) n none (left ++ right)

/-- Likelihood below an incoming branch, given the nucleotide at the upper endpoint. Only
internal nucleotide states are summed out. -/
def GeneTree.edgeMass {n : ℕ} (state : Fin n → Fin 4) : GeneTree n → Fin 4 → ℝ
  | .leaf i δ, a => jcProb 1 δ a (state i)
  | .node l r δ, a => ∑ b, jcProb 1 δ a b * l.edgeMass state b * r.edgeMass state b

/-- Mass of the observed leaf states at a site on a gene tree. The root nucleotide is uniform
and the fictitious incoming root edge is not used. -/
def GeneTree.siteMass {n : ℕ} (state : Fin n → Fin 4) : GeneTree n → ℝ
  | .leaf _ _ => 1 / 4
  | .node l r _ => (∑ a, l.edgeMass state a * r.edgeMass state a) / 4

/-- Probability of an alignment in the MSC–JC model: multiply over independent loci, and at
each locus integrate the product of site likelihoods over a single shared gene genealogy. -/
def SpeciesPhylogeny.alignmentMass {m k n : ℕ} (S : SpeciesPhylogeny n)
    (observed : Alignment m k n) : ℝ :=
  ∏ i, S.geneExpectation fun G => ∏ j, G.siteMass (observed i j)

end Domains.Biology.Phylogenetics.StochasticFarris
