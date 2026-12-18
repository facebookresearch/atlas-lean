/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Internode-distance moments under the multispecies coalescent

The original finite cluster-split distances, product-sample weights, means and variances.
These definitions retain their original names and bodies; the proved variance lower bound
is in `Domains.Biology.PopulationGenetics.InternodeDistanceVariance`.
-/

@[expose] public section

namespace WantedExt.Biology.InternodeDistanceVarianceWanted

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped BigOperators

/-- Every species labels exactly one leaf. -/
def WellFormed {n : ℕ} (T : SpeciesTree n) : Prop :=
  T.shape.leaves = (Finset.univ : Finset (Fin n)).val

/-- Lengths in a subtree, including its incoming edge. Pendant lengths are supplied separately
because `SpeciesTree` omits them when sampling one lineage per species. -/
def subtreeLengths {n : ℕ} (pendant : Fin n → ℝ) : SpeciesTree n → List ℝ
  | .leaf i => [pendant i]
  | .node l r t => t :: (subtreeLengths pendant l ++ subtreeLengths pendant r)

/-- Lengths of all edges below the root, excluding its unused stored value. -/
def branchLengths {n : ℕ} (pendant : Fin n → ℝ) : SpeciesTree n → List ℝ
  | .leaf _ => []
  | .node l r _ => subtreeLengths pendant l ++ subtreeLengths pendant r

/-- The minimum over all actual branches, including pendant branches, is exactly `f`. -/
def ShortestBranchLength {n : ℕ} (T : SpeciesTree n) (pendant : Fin n → ℝ) (f : ℝ) : Prop :=
  f ∈ branchLengths pendant T ∧ ∀ t ∈ branchLengths pendant T, f ≤ t

/-- Unordered edge splits of the unrooted topology. The full cluster contributes no edge;
complementary root-child clusters give one split after suppressing the degree-two root. -/
def unrootedSplits {n : ℕ} (G : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  (G.erase Finset.univ).image fun A => {A, Finset.univ \ A}

/-- Number of unrooted edges separating `x` and `y`, including pendant edges: the splits of
`unrootedSplits G` that put `x` and `y` on different sides. -/
noncomputable def internodeDistance {n : ℕ} (G : Finset (Finset (Fin n)))
    (x y : Fin n) : ℕ := by
  classical
  exact ((unrootedSplits G).filter fun s => ∃ A ∈ s, x ∈ A ∧ y ∉ A).card

/-- Product over the `m` genes of the MSC weight `geneTreeProb T (· = sample j)` of the rooted
cluster set `sample j`: the probability of this sample when `T.NonnegLengths`, a signed
weight otherwise. `internodeDistance` depends only on the unrooted edge splits of these
cluster sets. -/
noncomputable def geneSampleProb {n m : ℕ} (T : SpeciesTree n)
    (sample : Fin m → Finset (Finset (Fin n))) : ℝ :=
  ∏ j, geneTreeProb T (· = sample j)

/-- Average internode distance over the `m` sampled genes. -/
noncomputable def internodeEstimator {n m : ℕ}
    (sample : Fin m → Finset (Finset (Fin n))) (x y : Fin n) : ℝ :=
  (∑ j, (internodeDistance (sample j) x y : ℝ)) / (m : ℝ)

/-- Mean of `internodeEstimator` under the product MSC weights `geneSampleProb`: its
expectation under the MSC law when `T.NonnegLengths`. -/
noncomputable def internodeMean {n : ℕ} (T : SpeciesTree n) (m : ℕ) (x y : Fin n) : ℝ :=
  ∑ sample : Fin m → Finset (Finset (Fin n)),
    geneSampleProb T sample * internodeEstimator sample x y

/-- Variance of the actual average of independent genes, as a finite sum of squared centered
values. Nonnegative branch lengths make the MSC weights a probability law. -/
noncomputable def internodeVariance {n : ℕ} (T : SpeciesTree n) (m : ℕ) (x y : Fin n) : ℝ :=
  ∑ sample : Fin m → Finset (Finset (Fin n)),
    geneSampleProb T sample * (internodeEstimator sample x y - internodeMean T m x y) ^ 2

end WantedExt.Biology.InternodeDistanceVarianceWanted
