/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.WeightedNearestNeighbor
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cell-specific modality weights and the weighted nearest neighbor graph

Deferred properties of the weighted nearest neighbor (WNN) construction of
`Domains.Biology.Omics.WeightedNearestNeighbor`, stated over its `Data`. The results main
already proves there (the prediction average, the affinity range and plateau, the first
neighbor, the ratio threshold at `1`, the weight range, sum, order and two-modality formula,
and the existence of neighborhoods) are not restated.

Source: Y. Hao, S. Hao, E. Andersen-Nissen, et al., "Integrated analysis of multimodal
single-cell data", Cell 184 (2021), 3573–3587, STAR Methods,
https://doi.org/10.1016/j.cell.2021.04.048. The paper fixes `ε = 10⁻⁴`, takes the bandwidth
of cell `i` to be the average Euclidean distance from `i` to the 20 cells with the lowest
non-zero Jaccard similarity, and uses 20 neighbors by default; `Data` leaves the bandwidth,
`ε` and the neighbor count free. The paper states the construction and that the weights are
non-negative and sum to 1. The statements below are derived here, not stated in the source.
-/

@[expose] public section

namespace WantedExt.Biology.WeightedNearestNeighborWanted

open Finset Domains.Biology.Omics.WeightedNearestNeighbor

variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℝ (E m)]
  {N k : ℕ}

/-- **Exponential decay of the affinity.** Beyond the first-neighbor distance `ρ` of cell `i` in
modality `m`, the affinity to `y` is `exp (-(d - ρ) / (σ - ρ))`, where `d` is the distance of
`y` from the profile of `i` and `σ` its bandwidth. Derived here, not stated in the source. -/
theorem_wanted affinity_eq_exp_of_lt (D : Data M E N k) (m : M) (i : Fin (N + 2)) (y : E m)
    (_h : D.localConnectivity m i < dist (D.profile m i) y) :
    D.affinity m i y = Real.exp (-(dist (D.profile m i) y - D.localConnectivity m i) /
      (D.bandwidth m i - D.localConnectivity m i))

/-- **Ratio threshold.** For distinct modalities `m` and `n` and every real `t`, the stabilized
ratio exceeds `t` exactly when `t (A(m, n) + ε) < A(m, m)`, where `A(p, q)` is the affinity in
modality `p` to the prediction from modality `q`. Derived here, not stated in the source. -/
theorem_wanted lt_affinityRatio_iff (D : Data M E N k) (m n : M) (i : Fin (N + 2)) (t : ℝ)
    (_hne : m ≠ n) :
    t < D.affinityRatio i m n ↔
      t * (D.predictionAffinity m n i + D.ε) < D.predictionAffinity m m i

/-- **A ratio above one means a better own prediction.** For distinct modalities `m` and `n`, if
the ratio for target `m` and predictor `n` exceeds `1`, the prediction of cell `i`'s
`m`-profile from its `m`-neighbors is strictly closer than the one from its `n`-neighbors.
Derived here, not stated in the source. -/
theorem_wanted dist_prediction_lt_of_one_lt_affinityRatio (D : Data M E N k) (m n : M)
    (i : Fin (N + 2)) (_hne : m ≠ n) (_h : 1 < D.affinityRatio i m n) :
    dist (D.profile m i) (D.prediction m m i) < dist (D.profile m i) (D.prediction m n i)

/-- **Equal affinities.** For distinct modalities `m` and `n` with `A(m, m) = A(m, n)`, the ratio
is below `1` and differs from `1` by exactly `ε / (A(m, n) + ε)`. Derived here, not stated in
the source. -/
theorem_wanted affinityRatio_of_predictionAffinity_eq (D : Data M E N k) (m n : M)
    (i : Fin (N + 2)) (_hne : m ≠ n)
    (_h : D.predictionAffinity m m i = D.predictionAffinity m n i) :
    D.affinityRatio i m n < 1 ∧
      |D.affinityRatio i m n - 1| = D.ε / (D.predictionAffinity m n i + D.ε)

/-- **Ratio near one under small noise.** For distinct modalities `m` and `n` and `δ ≥ 0`, if
`|A(m, m) - A(m, n)| ≤ δ A(m, n)` and `ε ≤ δ A(m, n)`, then the ratio is within `2 δ` of `1`.
Derived here, not stated in the source. -/
theorem_wanted abs_affinityRatio_sub_one_le (D : Data M E N k) (m n : M) (i : Fin (N + 2))
    (δ : ℝ) (_hne : m ≠ n) (_hδ : 0 ≤ δ)
    (_hclose : |D.predictionAffinity m m i - D.predictionAffinity m n i| ≤
      δ * D.predictionAffinity m n i)
    (_hsmall : D.ε ≤ δ * D.predictionAffinity m n i) :
    |D.affinityRatio i m n - 1| ≤ 2 * δ

/-- **A noisy modality weighs less than an informative one.** Let `δ ≥ 0`. Suppose every
cross-prediction of modality `m` is close to its own prediction (`|A(m, m) - A(m, n)| ≤
δ A(m, n)` and `ε ≤ δ A(m, n)` for all `n ≠ m`), and every ratio of modality `p` exceeds
`1 + 2 δ`. Then the weight of `m` at cell `i` is strictly below that of `p`. Derived here, not
stated in the source. -/
theorem_wanted modalityWeight_lt_of_noise [Fintype M] [DecidableEq M] [Nontrivial M]
    (D : Data M E N k) (i : Fin (N + 2)) (m p : M) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hclose : ∀ n : M, n ≠ m →
      |D.predictionAffinity m m i - D.predictionAffinity m n i| ≤
        δ * D.predictionAffinity m n i)
    (_hsmall : ∀ n : M, n ≠ m → D.ε ≤ δ * D.predictionAffinity m n i)
    (_hinformative : ∀ n : M, n ≠ p → 1 + 2 * δ < D.affinityRatio i p n) :
    D.modalityWeight i m < D.modalityWeight i p

/-- **Single-modality weights.** For normalized weights `w` that vanish off modality `m`, the
`w`-weighted affinity from cell `i` to `j` is the `m`-affinity, and the top-`(k + 1)` choices
among the candidates of `i` by that score are exactly the `(k + 1)`-subsets of the candidates
whose members are no farther from `i` in modality `m` than any unselected candidate. Derived
here, not stated in the source. -/
theorem_wanted single_modality [Fintype M] (D : Data M E N k) (i : Fin (N + 2)) (m : M)
    (w : M → ℝ) (_hnormalized : ∑ n, w n = 1) (_hvanish : ∀ n : M, n ≠ m → w n = 0) :
    (∀ j : Fin (N + 2), ∑ n, w n * D.affinity n i (D.profile n j) =
      D.affinity m i (D.profile m j)) ∧
    ∀ S : Finset (Fin (N + 2)),
      (k + 1 ≤ (D.candidates i).card ∧
        Cslib.Databases.IsTopKAmong (fun j => ∑ n, w n * D.affinity n i (D.profile n j))
          (k + 1) (D.candidates i) S) ↔
        S ⊆ D.candidates i ∧ S.card = k + 1 ∧
          ∀ j ∈ S, ∀ l ∈ D.candidates i, l ∉ S →
            dist (D.profile m i) (D.profile m j) ≤ dist (D.profile m i) (D.profile m l)

/-- **Asymmetry of the WNN graph.** There is a two-modality dataset on three cells, with
one-dimensional Euclidean profiles and one prediction neighbor, whose weighted affinity is not
symmetric and whose WNN neighborhoods `G` contain some `j ∈ G i` with `i ∉ G j`. Derived here,
not stated in the source. -/
theorem_wanted exists_asymmetric :
    ∃ A : Data Bool (fun _ => EuclideanSpace ℝ (Fin 1)) 1 0,
      (∃ i j : Fin 3, A.weightedAffinity i j ≠ A.weightedAffinity j i) ∧
        ∃ G : Fin 3 → Finset (Fin 3),
          (∀ i : Fin 3, A.IsWNNNeighborhood i (G i)) ∧
            ∃ i j : Fin 3, j ∈ G i ∧ i ∉ G j

end WantedExt.Biology.WeightedNearestNeighborWanted
