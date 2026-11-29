/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent

/-! # Depth characterization of anomaly-producing species trees -/

@[expose] public section

namespace WantedExt.Biology.DepthCharacterizationWanted

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent

/-- Every species in `Fin n` labels exactly one leaf. -/
def WellFormed {n : ℕ} (ψ : SpeciesTree n) : Prop :=
  ψ.shape.leaves = (Finset.univ : Finset (Fin n)).val

/-- Maximum number of edges from a leaf to the root, with no edge above the root. -/
def depth {n : ℕ} : SpeciesTree n → ℕ
  | .leaf _ => 0
  | .node l r _ => max (depth l) (depth r) + 1

/-- All lengths stored at internal vertices, including this subtree's root, are positive. -/
def PositiveInternalLengths {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r t => PositiveInternalLengths l ∧ PositiveInternalLengths r ∧ 0 < t

/-- Internal edges below the root have positive lengths; the stored root value is unrestricted.
Real lengths are finite, and pendant lengths are absent with one lineage per species. -/
def AdmissibleLengths {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r _ => PositiveInternalLengths l ∧ PositiveInternalLengths r

/-- The root has an internal child, so an internal edge starts at the root. -/
def HasInternalChild {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => False
  | .node (.leaf _) (.leaf _) _ => False
  | .node _ _ _ => True

/-- Two consecutive internal edges occur on an ancestor–descendant path anywhere in the tree. -/
def HasConsecutiveInternalBranches {n : ℕ} : SpeciesTree n → Prop
  | .leaf _ => False
  | .node l r _ =>
      HasInternalChild l ∨ HasInternalChild r ∨
        HasConsecutiveInternalBranches l ∨ HasConsecutiveInternalBranches r

/-- A different labelled gene topology is strictly more probable than the matching topology.
Cluster sets identify unordered topologies, so exchanging children does not change the event. -/
def Anomalous {n : ℕ} (σ g : SpeciesTree n) : Prop :=
  WellFormed g ∧ g.clusters ≠ σ.clusters ∧
    geneTreeProb σ (· = σ.clusters) < geneTreeProb σ (· = g.clusters)

/-- Some admissible assignment of lengths to the selected topology admits an anomalous gene
topology. Equality of shapes changes only lengths in the selected planar representative. -/
def ProducesAnomalies {n : ℕ} (ψ : SpeciesTree n) : Prop :=
  ∃ σ : SpeciesTree n, σ.shape = ψ.shape ∧ AdmissibleLengths σ ∧
    ∃ g : SpeciesTree n, Anomalous σ g

/-- A rooted binary labelled species-tree topology, with each species occurring exactly once,
produces anomalous gene trees under the multispecies coalescent with one lineage per species
if and only if its depth is at least three; equivalently, if and only if it contains two
consecutive internal branches in an ancestor–descendant relationship. Branch lengths range
over positive finite real values on non-root internal edges, and depth counts leaf-to-root
edges, excluding an edge above the root.

Source: N. A. Rosenberg, "Discordance of species trees with their most likely gene trees:
a unifying principle", Molecular Biology and Evolution 30(12) (2013), 2709–2713,
Equations 1–2, Theorem 1 and its proof, https://doi.org/10.1093/molbev/mst160. -/
public theorem_wanted producesAnomalies_iff_depth_ge_three (n : ℕ) (ψ : SpeciesTree n)
    (hψ : WellFormed ψ) :
    (ProducesAnomalies ψ ↔ 3 ≤ depth ψ) ∧
      (ProducesAnomalies ψ ↔ HasConsecutiveInternalBranches ψ)

end WantedExt.Biology.DepthCharacterizationWanted
