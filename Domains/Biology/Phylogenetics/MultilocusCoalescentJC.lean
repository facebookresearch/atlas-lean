/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import Domains.Biology.Phylogenetics.StochasticFarris
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Probability.Distributions.Exponential

/-!
# Multilocus coalescent observations with branch-specific mutation rates

The species topology is the multispecies-coalescent tree, supplemented by terminal times and
one mutation rate per clade. Gene branches accumulate expected substitutions through each
population. Conditional on the one gene tree drawn for a locus, all sites have independent
Jukes–Cantor histories, each with a uniform root state. Loci have independent genealogies.

Source: Dasarathy, Mossel, Nowak and Roch, arXiv:1707.04300v1, §2.1 (Definitions 1–2 and
Jukes–Cantor evolution), §2.3 (Definition 3) and Appendix A, Algorithms 3–4. The root
population lasts indefinitely with a finite positive mutation rate; Algorithm 4 prints an
infinite mutation rate there. The site likelihood uses §2.1's transition (mutation excludes
the current symbol), not Algorithm 3's wording about a uniform draw among all symbols.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open MathlibExt.Biology.Phylogenetics.JukesCantor
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree)

namespace Domains.Biology.Phylogenetics.StochasticFarris

/-- Species phylogeny carrying the branch lengths and mutation rates used by the observation
law. Terminal times supplement the existing `SpeciesTree`. A branch is keyed by its descendant
leaf set, and the mutation rate of the root population is the rate at the full leaf set.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, Definition 1 and the root population in Appendix A, Algorithm 4. -/
structure SpeciesPhylogeny (n : ℕ) where
  /-- The rooted binary topology and coalescent branch lengths. -/
  tree : SpeciesTree n
  /-- The sampled species' terminal branch lengths in coalescent units. -/
  terminalTime : Fin n → ℝ
  /-- Expected substitutions per coalescent time unit in each population. -/
  mutationRate : Finset (Fin n) → ℝ

/-- Each label occurs once. The rates (including that of the root population) lie in the
prescribed interval, as do the positive terminal times and the finite internal times. The
root population has no upper time endpoint; the stored fictitious root length is ignored.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, Definition 1 and Theorem 1 in §2.2; positivity at the root is the finite-rate convention. -/
def SpeciesPhylogeny.Admissible {n : ℕ} (S : SpeciesPhylogeny n)
    (μmin μmax fLeaf gLeaf f g : ℝ) : Prop :=
  let rec bounded : SpeciesTree n → Prop
    | .leaf i => 0 < S.terminalTime i ∧ S.terminalTime i ∈ Set.Ioo fLeaf gLeaf
    | .node l r t => t ∈ Set.Ioo f g ∧ bounded l ∧ bounded r
  S.tree.shape.leaves = (univ : Finset (Fin n)).val ∧
    (∀ s ∈ S.tree.clusters, S.mutationRate s ∈ Set.Ioo μmin μmax) ∧
    match S.tree with
    | .leaf i => 0 < S.terminalTime i ∧ S.terminalTime i ∈ Set.Ioo fLeaf gLeaf
    | .node l r _ => bounded l ∧ bounded r

/-- The expected substitutions from the species root to each leaf, summing the weighted
population lengths on its ancestral path.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.3, Definition 3. -/
def SpeciesPhylogeny.heights {n : ℕ} (S : SpeciesPhylogeny n) (x : Fin n) : ℝ :=
  let rec through : SpeciesTree n → ℝ
    | .leaf i => if i = x then S.terminalTime i * S.mutationRate {i} else 0
    | t@(.node l r time) =>
      (if x ∈ t.taxa then time * S.mutationRate t.taxa else 0) + through l + through r
  match S.tree with
  | .leaf _ => 0
  | .node l r _ => through l + through r

/-- An existing branch-length tree paired with its incoming length while it forms part of a
coalescent forest. Dropping the first component discards the fictitious root edge.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, Definition 2, and Appendix A, Algorithm 4 (root-extended trees). -/
abbrev GeneTree (n : ℕ) := ℝ × BranchLengthTree (Fin n)

/-- Advance the root-edge length by the elapsed, mutation-rate-weighted time.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4, steps that extend the root edges. -/
def GeneTree.elongate {n : ℕ} (δ : ℝ) (tree : GeneTree n) : GeneTree n :=
  (tree.1 + δ, tree.2)

/-- All unordered pairs of distinct roots, represented with increasing indices.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4, uniform pair selection; ordered indices are a Lean convention. -/
def rootPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  univ.filter fun p => p.1 < p.2

/-- Coalesce the indexed pair at the current time. Keep unchanged the other extended trees
and add the new tree with a zero-length root edge.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4, joining a pair and retaining the other roots. -/
def coalesce {n : ℕ} (forest : List (GeneTree n)) (p : Fin forest.length × Fin forest.length) :
    List (GeneTree n) :=
  let left := forest.get p.1
  let right := forest.get p.2
  (0, BranchLengthTree.node left.1 left.2 right.1 right.2) ::
    ((forest.zipIdx).filter fun entry => entry.2 != p.1.val && entry.2 != p.2.val).map Prod.fst

/-- Expectation of a continuation after one population. `endTime = none` denotes the infinite
root population. At `r` roots, draw an exponential clock of rate `r choose 2` and a uniform
unordered pair. If the clock reaches a finite boundary, advance without a merger; otherwise
advance all root edges and merge that pair. Each merger decreases the number of roots, so a
fuel of the number of sampled species is sufficient in the species-tree recursion.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4; the finite recursion budget is an implementation choice. -/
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
are sampled independently, by nested integration, before they share their parent population.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4, recursive population sampling. -/
def SpeciesPhylogeny.exitExpectation {n : ℕ} (S : SpeciesPhylogeny n) :
    SpeciesTree n → (List (GeneTree n) → ℝ) → ℝ
  | .leaf i, finish => finish [(S.terminalTime i * S.mutationRate {i}, .leaf i)]
  | t@(.node l r time), finish =>
    S.exitExpectation l fun left => S.exitExpectation r fun right =>
      withinPopulation (S.mutationRate t.taxa) finish n (some time) (left ++ right)

/-- Expectation over the mutation-weighted gene tree at one locus. The infinite root
population merges all remaining roots and the fictitious top edge is discarded by the
site likelihood. `0` is the fallback if a forest with more than one root is returned.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix A, Algorithm 4, with the extra root edge discarded. -/
def SpeciesPhylogeny.geneExpectation {n : ℕ} (S : SpeciesPhylogeny n)
    (test : GeneTree n → ℝ) : ℝ :=
  match S.tree with
  | .leaf i => test (0, .leaf i)
  | .node l r _ => S.exitExpectation l fun left => S.exitExpectation r fun right =>
      withinPopulation (S.mutationRate univ)
        (fun fs => match fs with | [g] => test g | _ => 0) n none (left ++ right)

/-- The conditional probability of the observed states at one site, using the column
likelihood of the Jukes–Cantor generator with rate one and uniform root mass `1/4`. The
fictitious incoming root edge is not part of that likelihood.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, Jukes–Cantor site evolution with a uniform root nucleotide. -/
def GeneTree.siteMass {n : ℕ} (state : Fin n → Fin 4) (G : GeneTree n) : ℝ :=
  G.2.columnLik (jcRateMatrix 1) (fun _ => 1 / 4) state

/-- Probability of an alignment in the MSC–JC model: multiply over independent loci, and at
each locus integrate the product of site likelihoods over a single shared gene genealogy.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, independent loci and conditional sampling of sites. -/
def SpeciesPhylogeny.alignmentMass {m k n : ℕ} (S : SpeciesPhylogeny n)
    (observed : Alignment m k n) : ℝ :=
  ∏ i, S.geneExpectation fun G => ∏ j, G.siteMass (observed i j)

end Domains.Biology.Phylogenetics.StochasticFarris
