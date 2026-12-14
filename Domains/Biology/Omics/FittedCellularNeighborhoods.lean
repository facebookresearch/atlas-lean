/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CellularNeighborhoods

/-!
# The cellular-neighbourhood workflow from a fitted clustering

The input coordinates and per-cell labels are given. For each cell, the spatial window is
selected within its own imaging region, but the window features are passed to one clustering
call. The clustering implementation and the identification of the artifact cluster are inputs;
this development specifies the preprocessing and the postprocessing, not a reimplementation of
MiniBatchKMeans or an optimality claim.
-/

@[expose] public section

namespace Domains.Biology.Omics.CellularNeighborhoods

open Finset

/-- **Ten-cell windows within imaging regions.** Given `n` indexed planar cells, their imaging
regions and a proposed window for each cell, every window includes its own cell, has exactly ten
members from its region, and selects no member farther away than an unselected cell from that
region. Equal distances at the cutoff allow either choice, except that the center is retained.
If any occupied region has fewer than ten cells, it admits no such windows.

Source: [Schürch et al., *Coordinated Cellular Neighborhoods Orchestrate Antitumoral Immunity at
the Colorectal Cancer Invasive Front*
(STAR Methods, “Neighborhood identification”, Fig. 4A.1)][schurch2020neighborhoods].
The paper describes planar ten-nearest windows including the center; the accompanying
[notebook](https://github.com/nolanlab/NeighborhoodCoordination/blob/d6e309c6404c00d26b80ee0bad72a3a36794ed33/Neighborhoods/Neighborhood%20Identification.ipynb)
(`get_windows` and the grouping by region) makes the regional restriction explicit. -/
structure IsTenCellRegionalWindowFamily {n : ℕ} {Region : Type*}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (region : Fin n → Region)
    (W : Fin n → Finset (Fin n)) : Prop where
  center_mem : ∀ i, i ∈ W i
  card_eq : ∀ i, (W i).card = 10
  same_region : ∀ i j, j ∈ W i → region j = region i
  dist_le : ∀ i j l, j ∈ W i → region l = region i → l ∉ W i →
    dist (x i) (x j) ≤ dist (x i) (x l)

/-- **Cellular neighbourhoods from composition vectors and fitted labels.** For `n` indexed
planar cells, choose ten-cell windows `W` in their imaging regions, including the center, and
let `cellType` give each cell one of twenty-nine labels, including the imaging-artifact label.
The feature at each cell is its own window's vector of twenty-nine type frequencies, counting
all ten members and dividing by ten. Pass these vectors together, indexed by cell, to
`fitPredict`, the externally supplied ten-cluster labelling operation. Each cell gets its own
window's returned label, except that cells in the designated `artifactCluster` get `none`.
The other labels are retained without renumbering. The removed label indexes a fitted cluster,
not one of the twenty-nine raw cell types. No claim is made about what cluster the solver finds,
whether all its labels are occupied, or how the artifact cluster is identified.

Source: [Schürch et al., *Coordinated Cellular Neighborhoods Orchestrate Antitumoral Immunity at
the Colorectal Cancer Invasive Front*
(STAR Methods, “Neighborhood identification”; Fig. 4A–B)][schurch2020neighborhoods].
Their fit uses scikit-learn's MiniBatchKMeans. Here `fitPredict` deliberately supplies that step
externally; the definition does not specify its updates or infer the artifact cluster from the
raw labels. -/
noncomputable def fittedNeighborhoodLabels {n : ℕ} {Region : Type*}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {region : Fin n → Region}
    (cellType : Fin n → Fin 29)
    (W : {W : Fin n → Finset (Fin n) // IsTenCellRegionalWindowFamily x region W})
    (fitPredict : (Fin n → EuclideanSpace ℝ (Fin 29)) → Fin n → Fin 10)
    (artifactCluster : Fin 10) (i : Fin n) : Option (Fin 10) :=
  let label := fitPredict (composition cellType ∘ W.val) i
  if label = artifactCluster then none else some label

end Domains.Biology.Omics.CellularNeighborhoods
