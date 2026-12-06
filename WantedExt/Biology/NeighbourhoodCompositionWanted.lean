/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Neighbourhood composition vectors and cellular neighbourhoods -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.NeighbourhoodCompositionWanted

open Finset Cslib.MachineLearning.KMeans

/-- A window contains its cell and has size `k`; selected cells are no farther from the
cell than excluded cells. Equal distances allow arbitrary choices. -/
def IsNearestWindow {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (i : Fin n) (s : Finset (Fin n)) : Prop :=
  i ∈ s ∧ s.card = k ∧
    ∀ j ∈ s, ∀ l, l ∉ s → dist (x i) (x j) ≤ dist (x i) (x l)

/-- A finite tissue admits windows containing each cell and its `k - 1` nearest other
cells. Each window's cell-type frequencies form a probability vector. Clustering these
indexed vectors into `m` nonempty groups globally minimizes the squared Euclidean
`cost`, with `centroid` as each cluster's mean. The label `a i` of the vector of cell `i`
is also that cell's cellular-neighbourhood label, and `N r` is the corresponding class.

The bounds `1 ≤ k ≤ n` ensure windows exist, and `1 ≤ m ≤ n` ensure a partition into
exactly `m` nonempty groups exists; empty clusters are excluded. Cell types are indexed
by `Fin T`, with `T ≥ 1`. Repeated positions and composition vectors retain their cell
indices and multiplicities. Distance ties and minimizing partitions need not be unique.
Simplex membership is expressed by nonnegative coordinates with sum one.

Source: Schurch CM, Bhate SS, Barlow GL, et al., "Coordinated cellular neighborhoods
orchestrate antitumoral immunity at the colorectal cancer invasive front", Cell 182
(2020), 1341–1359, STAR Methods, "Neighborhood identification",
https://doi.org/10.1016/j.cell.2020.07.005. -/
public theorem_wanted exists_cellular_neighbourhoods (n T k m : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (c : Fin n → Fin T)
    (hT : 1 ≤ T) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ W : Fin n → Finset (Fin n),
      (∀ i, IsNearestWindow x k i (W i)) ∧
      ∃ v : Fin n → EuclideanSpace ℝ (Fin T),
        (∀ i t, v i t = (∑ j ∈ W i, if c j = t then (1 : ℝ) else 0) / (k : ℝ)) ∧
        (∀ i, (∀ t, 0 ≤ v i t) ∧ ∑ t, v i t = 1) ∧
        ∃ (a : Fin n → Fin m) (μ : Fin m → EuclideanSpace ℝ (Fin T))
            (N : Fin m → Finset (Fin n)),
          Function.Surjective a ∧
          (∀ r, N r = univ.filter (fun i => a i = r)) ∧
          (∀ r, μ r = centroid v (N r)) ∧
          cost v a μ = ∑ r, ∑ i ∈ N r, ‖v i - μ r‖ ^ 2 ∧
          (∀ (b : Fin n → Fin m) (ν : Fin m → EuclideanSpace ℝ (Fin T)),
            Function.Surjective b → cost v a μ ≤ cost v b ν) ∧
          (∀ i r, i ∈ N r ↔ a i = r)

end WantedExt.Biology.NeighbourhoodCompositionWanted
