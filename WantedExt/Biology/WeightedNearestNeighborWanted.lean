/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-! # Cell-specific modality weights and the weighted nearest neighbor graph -/

@[expose] public noncomputable section

namespace WantedExt.Biology.WeightedNearestNeighborWanted

open Finset

/-- Euclidean measurements with a complete, distance-ordered ranking of non-self cells.
There are `N + 2` cells and `k` prediction neighbors; ranks start at zero. -/
structure Measurements (M : Type*) (d : M → ℕ) (N k : ℕ) where
  profile (m : M) : Fin (N + 2) → EuclideanSpace ℝ (Fin (d m))
  rank (m : M) (i : Fin (N + 2)) : Fin (N + 1) ≃ {j : Fin (N + 2) // j ≠ i}
  ordered (m : M) (i : Fin (N + 2)) :
    Monotone fun a => dist (profile m i) (profile m (rank m i a).val)
  k_pos : 0 < k
  enough : k ≤ N + 1
  bandwidth (m : M) (i : Fin (N + 2)) : ℝ
  bandwidth_gt (m : M) (i : Fin (N + 2)) :
    dist (profile m i) (profile m (rank m i 0).val) < bandwidth m i
  ε : ℝ
  ε_pos : 0 < ε

def localConnectivity {M : Type*} {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (m : M) (i : Fin (N + 2)) : ℝ :=
  dist (D.profile m i) (D.profile m (D.rank m i 0).val)

def affinity {M : Type*} {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (m : M) (i : Fin (N + 2))
    (y : EuclideanSpace ℝ (Fin (d m))) : ℝ :=
  Real.exp (-max (dist (D.profile m i) y - localConnectivity D m i) 0 /
    (D.bandwidth m i - localConnectivity D m i))

def prediction {M : Type*} {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (m n : M) (i : Fin (N + 2)) :
    EuclideanSpace ℝ (Fin (d m)) :=
  univ.centroid ℝ fun a : Fin k => D.profile m (D.rank n i (a.castLE D.enough)).val

def predictionAffinity {M : Type*} {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (m n : M) (i : Fin (N + 2)) : ℝ :=
  affinity D m i (prediction D m n i)

def affinityRatio {M : Type*} {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (i : Fin (N + 2)) (m n : M) : ℝ :=
  predictionAffinity D m m i / (predictionAffinity D m n i + D.ε)

def rowMass {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (i : Fin (N + 2)) (m : M) : ℝ :=
  ∑ n ∈ univ.erase m, Real.exp (affinityRatio D i m n)

def modalityWeight {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (i : Fin (N + 2)) (m : M) : ℝ :=
  rowMass D i m / ∑ p, rowMass D i p

def similarityWith {M : Type*} [Fintype M] {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (w : M → ℝ) (i j : Fin (N + 2)) : ℝ :=
  ∑ m, w m * affinity D m i (D.profile m j)

def weightedSimilarity {M : Type*} [Fintype M] [DecidableEq M]
    {d : M → ℕ} {N k : ℕ} (D : Measurements M d N k) (i j : Fin (N + 2)) : ℝ :=
  similarityWith D (modalityWeight D i) i j

/-- Each modality contributes its first 200 available non-self neighbors. -/
def candidates {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (i : Fin (N + 2)) : Finset (Fin (N + 2)) :=
  univ.biUnion fun m =>
    ((univ : Finset (Fin (N + 1))).filter fun a => a.val < 200).image
      fun a => (D.rank m i a).val

/-- Exactly `k` highest-scoring candidates, allowing arbitrary choices at tied cutoffs. -/
def IsNeighborhood {M : Type*} [Fintype M] [DecidableEq M] {d : M → ℕ} {N k : ℕ}
    (D : Measurements M d N k) (f : Fin (N + 2) → ℝ) (i : Fin (N + 2))
    (S : Finset (Fin (N + 2))) : Prop :=
  S ⊆ candidates D i ∧ S.card = k ∧
    ∀ j ∈ S, ∀ l ∈ candidates D i, l ∉ S → f l ≤ f j

/-- Properties of the WNN construction, including quantitative versions of the noise remarks. -/
structure Specification {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]
    {d : M → ℕ} {N k : ℕ} (D : Measurements M d N k) : Prop where
  prediction_average (m n : M) (i : Fin (N + 2)) :
    prediction D m n i = (k : ℝ)⁻¹ •
      ∑ a : Fin k, D.profile m (D.rank n i (a.castLE D.enough)).val
  affinity_range (m : M) (i : Fin (N + 2)) (y : EuclideanSpace ℝ (Fin (d m))) :
    affinity D m i y ∈ Set.Ioc 0 1
  affinity_plateau (m : M) (i : Fin (N + 2)) (y : EuclideanSpace ℝ (Fin (d m))) :
    affinity D m i y = 1 ↔ dist (D.profile m i) y ≤ localConnectivity D m i
  affinity_decay (m : M) (i : Fin (N + 2)) (y : EuclideanSpace ℝ (Fin (d m)))
      (h : localConnectivity D m i < dist (D.profile m i) y) :
    affinity D m i y = Real.exp (-(dist (D.profile m i) y - localConnectivity D m i) /
      (D.bandwidth m i - localConnectivity D m i))
  first_neighbor (m : M) (i : Fin (N + 2)) :
    affinity D m i (D.profile m (D.rank m i 0).val) = 1
  ratio_threshold (m n : M) (i : Fin (N + 2)) (t : ℝ) (hne : m ≠ n) :
    t < affinityRatio D i m n ↔
      t * (predictionAffinity D m n i + D.ε) < predictionAffinity D m m i
  better_prediction (m n : M) (i : Fin (N + 2)) (hne : m ≠ n)
      (h : 1 < affinityRatio D i m n) :
    dist (D.profile m i) (prediction D m m i) <
      dist (D.profile m i) (prediction D m n i)
  equal_affinities (m n : M) (i : Fin (N + 2)) (hne : m ≠ n)
      (h : predictionAffinity D m m i = predictionAffinity D m n i) :
    affinityRatio D i m n < 1 ∧
      |affinityRatio D i m n - 1| =
        D.ε / (predictionAffinity D m n i + D.ε)
  noise_approximation (m n : M) (i : Fin (N + 2)) (δ : ℝ) (hne : m ≠ n)
      (hδ : 0 ≤ δ)
      (hclose : |predictionAffinity D m m i - predictionAffinity D m n i| ≤
        δ * predictionAffinity D m n i)
      (hsmall : D.ε ≤ δ * predictionAffinity D m n i) :
    |affinityRatio D i m n - 1| ≤ 2 * δ
  weights_positive (i : Fin (N + 2)) (m : M) :
    modalityWeight D i m ∈ Set.Ioo 0 1
  weights_sum (i : Fin (N + 2)) : ∑ m, modalityWeight D i m = 1
  weight_order (i : Fin (N + 2)) (m n : M) :
    modalityWeight D i m < modalityWeight D i n ↔ rowMass D i m < rowMass D i n
  noise_weight (i : Fin (N + 2)) (m p : M) (δ : ℝ) (hδ : 0 ≤ δ)
      (hclose : ∀ n : M, n ≠ m →
        |predictionAffinity D m m i - predictionAffinity D m n i| ≤
          δ * predictionAffinity D m n i)
      (hsmall : ∀ n : M, n ≠ m → D.ε ≤ δ * predictionAffinity D m n i)
      (hinformative : ∀ n : M, n ≠ p → 1 + 2 * δ < affinityRatio D i p n) :
    modalityWeight D i m < modalityWeight D i p
  two_modalities (e : M ≃ Bool) (i : Fin (N + 2)) (b : Bool) :
    modalityWeight D i (e.symm b) =
      Real.exp (affinityRatio D i (e.symm b) (e.symm (!b))) /
        (Real.exp (affinityRatio D i (e.symm true) (e.symm false)) +
          Real.exp (affinityRatio D i (e.symm false) (e.symm true)))
  neighborhood_exists (i : Fin (N + 2)) :
    (∃ S : Finset (Fin (N + 2)), IsNeighborhood D (weightedSimilarity D i) i S) ↔
      k ≤ (candidates D i).card
  single_modality (i : Fin (N + 2)) (m : M) (w : M → ℝ)
      (hnormalized : ∑ n, w n = 1) (hvanish : ∀ n : M, n ≠ m → w n = 0) :
    (∀ j : Fin (N + 2), similarityWith D w i j = affinity D m i (D.profile m j)) ∧
      (∀ S : Finset (Fin (N + 2)), IsNeighborhood D (similarityWith D w i) i S ↔
        S ⊆ candidates D i ∧ S.card = k ∧
          ∀ j ∈ S, ∀ l ∈ candidates D i, l ∉ S →
            dist (D.profile m i) (D.profile m j) ≤ dist (D.profile m i) (D.profile m l))
  asymmetric_example :
    ∃ A : Measurements Bool (fun _ => 1) 1 1,
      (∃ i j : Fin 3, weightedSimilarity A i j ≠ weightedSimilarity A j i) ∧
        ∃ G : Fin 3 → Finset (Fin 3),
          (∀ i : Fin 3, IsNeighborhood A (weightedSimilarity A i) i (G i)) ∧
            ∃ i j : Fin 3, j ∈ G i ∧ i ∉ G j

/-- Cell-specific modality weights and the candidate-restricted WNN graph satisfy
`Specification`. Modalities form a finite type with at least two elements. Profiles use
modality-dependent Euclidean spaces, and `Measurements` requires nonempty prediction lists,
complete distance rankings, positive stabilization, and bandwidth above local connectivity.
The paper's cell count is `N + 2`; its neighbor count is `k`. Candidate lists are truncated
to the available cells when fewer than 200 exist, and neighborhoods exist exactly when
there are at least `k` candidates. Equal-distance and equal-score ties are permitted.

The exact ratio threshold includes the stabilizer: at `t = 1`, own affinity must exceed
cross affinity plus `ε`. Approximation to one requires both relative prediction error and
relative stabilization to be small. Weight comparisons use off-diagonal exponential row
mass; the informative row in `noise_weight` exceeds the quantitative noise bound.
Since finite exponential weights are strictly positive, the single-modality refinement
uses arbitrary normalized weights. Similarities and neighborhoods admit asymmetric examples.

Source: Y. Hao, S. Hao, E. Andersen-Nissen, et al., "Integrated analysis of multimodal
single-cell data", Cell 184 (2021), 3573–3587, STAR Methods, "Performing within and
cross-modality predictions", "Calculating cell-specific modality weights", "Calculating
a WNN graph", and "Extending WNN to process more than two simultaneously measured
modalities", https://doi.org/10.1016/j.cell.2021.04.048. -/
public theorem_wanted weightedNearestNeighbor_specification
    (M : Type*) [Fintype M] [DecidableEq M] [Nontrivial M]
    (d : M → ℕ) (N k : ℕ) (D : Measurements M d N k) : Specification D

end WantedExt.Biology.WeightedNearestNeighborWanted
