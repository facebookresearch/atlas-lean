/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Cell-specific modality weights and the weighted nearest neighbor graph

A modality supplies profiles, a distance-ordered ranking of the other cells (ties may be
broken arbitrarily), and a bandwidth at each cell. Predictions use the first `k + 1` neighbors
of the *predicting* modality but average profiles in the *predicted* modality. The kernel
subtracts the first-neighbor distance from both the distance and the bandwidth. Bandwidths
are inputs: their upstream estimation by shared-neighbor similarities is not modeled here.

The profile spaces can be real Euclidean spaces of different dimensions; the construction
also works in real normed spaces. Neither the kernel nor the final graph is symmetrized.

Source: Y. Hao et al., “Integrated analysis of multimodal single-cell data”, *Cell* 184(13)
(2021), 3573–3587.e29, STAR Methods, “Weighted Nearest Neighbor Analysis”,
<https://doi.org/10.1016/j.cell.2021.04.048>.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.WeightedNearestNeighbor

open Finset

/-- Inputs on `N + 2` cells, using `k + 1` distinct non-self neighbors. The ranking fixes a
consistent tie choice, including for the larger candidate pool. The paper uses `ε = 10⁻⁴`. -/
structure Data (M : Type*) (E : M → Type*) [∀ m, NormedAddCommGroup (E m)] (N k : ℕ) where
  /-- Low-dimensional profile of cell `i` in modality `m`. -/
  profile (m : M) : Fin (N + 2) → E m
  /-- A tie-broken ranking of all cells other than the focal cell. -/
  rank (m : M) (i : Fin (N + 2)) : Fin (N + 1) ≃ {j : Fin (N + 2) // j ≠ i}
  /-- Distances do not decrease along a ranking. -/
  ordered (m : M) (i : Fin (N + 2)) :
    Monotone fun a => dist (profile m i) (profile m (rank m i a).val)
  /-- Every ranking contains at least the requested number of prediction neighbors. -/
  enough : k + 1 ≤ N + 1
  /-- Local bandwidth of the affinity kernel at cell `i` in modality `m`. -/
  bandwidth (m : M) (i : Fin (N + 2)) : ℝ
  /-- Subtracting local connectivity leaves a strictly positive kernel scale. -/
  bandwidth_gt (m : M) (i : Fin (N + 2)) :
    dist (profile m i) (profile m (rank m i 0).val) < bandwidth m i
  /-- Stabilizer added to the cross-prediction affinity in each ratio's denominator. -/
  ε : ℝ
  /-- The stabilizer is strictly positive. -/
  ε_pos : 0 < ε

variable {M : Type*} {E : M → Type*} [∀ m, NormedAddCommGroup (E m)] {N k : ℕ}

namespace Data

variable (D : Data M E N k)

/-- The distance from the focal cell to its first neighbor in modality `m`. -/
def localConnectivity (m : M) (i : Fin (N + 2)) : ℝ :=
  dist (D.profile m i) (D.profile m (D.rank m i 0).val)

/-- The focal cell's affinity to any observed or predicted profile in its own modality space. -/
def affinity (m : M) (i : Fin (N + 2)) (y : E m) : ℝ :=
  Real.exp (-(max (dist (D.profile m i) y - D.localConnectivity m i) 0) /
    (D.bandwidth m i - D.localConnectivity m i))

/-- The affinity kernel is positive and never larger than one. -/
theorem affinity_mem_Ioc (m : M) (i : Fin (N + 2)) (y : E m) :
    D.affinity m i y ∈ Set.Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right _ _)) (sub_nonneg.mpr (D.bandwidth_gt m i).le))⟩

/-- The flat part of the kernel ends exactly at the first-neighbor distance. -/
theorem affinity_eq_one_iff (m : M) (i : Fin (N + 2)) (y : E m) :
    D.affinity m i y = 1 ↔ dist (D.profile m i) y ≤ D.localConnectivity m i := by
  have h : D.bandwidth m i - D.localConnectivity m i ≠ 0 := (sub_pos.mpr (D.bandwidth_gt m i)).ne'
  simp [affinity, Real.exp_eq_one_iff, div_eq_zero_iff, h]

/-- A cell has unit affinity to itself. -/
@[simp] theorem affinity_self (m : M) (i : Fin (N + 2)) : D.affinity m i (D.profile m i) = 1 :=
  (D.affinity_eq_one_iff ..).2 (by simpa only [dist_self, localConnectivity] using (dist_nonneg :
    0 ≤ dist (D.profile m i) (D.profile m (D.rank m i 0).val)))

/-- The first neighbor, including a coincident but distinct cell, also receives unit affinity. -/
@[simp] theorem affinity_first (m : M) (i : Fin (N + 2)) :
    D.affinity m i (D.profile m (D.rank m i 0).val) = 1 :=
  (D.affinity_eq_one_iff ..).2 le_rfl

variable [∀ m, NormedSpace ℝ (E m)]

/-- Centroid of the `m`-profiles of the focal cell's first `k + 1` neighbors ranked by `n`. -/
def prediction (m n : M) (i : Fin (N + 2)) : E m :=
  univ.centroid ℝ fun a : Fin (k + 1) => D.profile m (D.rank n i (a.castLE D.enough)).val

/-- The centroid is exactly the arithmetic average in the target modality. -/
theorem prediction_eq_average (m n : M) (i : Fin (N + 2)) :
    D.prediction m n i = ((k + 1 : ℕ) : ℝ)⁻¹ •
      ∑ a : Fin (k + 1), D.profile m (D.rank n i (a.castLE D.enough)).val := by
  unfold prediction Finset.centroid
  rw [affineCombination_eq_linear_combination _ _ _
    (sum_centroidWeights_eq_one_of_nonempty ℝ _ univ_nonempty)]
  simp [centroidWeights, Finset.smul_sum]

/-- Affinity in modality `m` to the prediction computed from the neighbors in modality `n`. -/
def predictionAffinity (m n : M) (i : Fin (N + 2)) : ℝ := D.affinity m i (D.prediction m n i)

/-- Within-modality affinity divided by cross-modality affinity **plus** `ε`. Only off-diagonal
values enter the weights. Equal prediction affinities thus give a ratio below, not equal to, one. -/
def affinityRatio (i : Fin (N + 2)) (m n : M) : ℝ :=
  D.predictionAffinity m m i / (D.predictionAffinity m n i + D.ε)

/-- The guard `ε > 0` and the strictly positive kernel make each stabilized ratio positive. -/
theorem affinityRatio_pos (i : Fin (N + 2)) (m n : M) : 0 < D.affinityRatio i m n :=
  div_pos (D.affinity_mem_Ioc m i _).1 (add_pos (D.affinity_mem_Ioc m i _).1 D.ε_pos)

/-- Beating the cross prediction by exactly `ε` gives ratio one; to exceed one the within
prediction must beat the cross prediction by *more* than the stabilizer. -/
theorem one_lt_affinityRatio_iff (i : Fin (N + 2)) (m n : M) :
    1 < D.affinityRatio i m n ↔ D.predictionAffinity m n i + D.ε < D.predictionAffinity m m i :=
  one_lt_div (add_pos (D.affinity_mem_Ioc m i _).1 D.ε_pos)

end Data

section Weights

variable [Fintype M] [DecidableEq M]

/-- The unnormalized contribution of a modality: sum exponentials over all *other* modalities.
For two modalities the sum has one term; this is not the exponential of a sum of ratios. -/
def rowMass (s : M → M → ℝ) (m : M) : ℝ := ∑ n ∈ univ.erase m, Real.exp (s m n)

variable [Nontrivial M]

private theorem rowMass_pos (s : M → M → ℝ) (m : M) : 0 < rowMass s m :=
  sum_pos (fun _ _ => Real.exp_pos _) ((erase_nonempty (mem_univ m)).2 univ_nontrivial)

/-- The total off-diagonal mass is strictly positive when there are two distinct modalities. -/
theorem totalMass_pos (s : M → M → ℝ) : 0 < ∑ p, rowMass s p :=
  sum_pos (fun p _ => rowMass_pos s p) univ_nonempty

/-- Softmax over ordered pairs of distinct modalities, summed over the predicting modality.
At least two modalities are needed for the normalizing mass to be positive. -/
def weightOf (s : M → M → ℝ) (m : M) : ℝ :=
  let total : {x : ℝ // 0 < x} := ⟨∑ p, rowMass s p, totalMass_pos s⟩
  rowMass s m / total.val

/-- Every modality has a strictly interior weight when there are at least two modalities. -/
theorem weightOf_mem_Ioo (s : M → M → ℝ) (m : M) : weightOf s m ∈ Set.Ioo 0 1 := by
  obtain ⟨n, h⟩ := exists_ne m
  exact ⟨div_pos (rowMass_pos s m) (totalMass_pos s), (div_lt_one (totalMass_pos s)).2
    (single_lt_sum h (mem_univ m) (mem_univ n) (rowMass_pos s n)
      (fun p _ _ => (rowMass_pos s p).le))⟩

/-- The grouped softmax sums to one. -/
theorem sum_weightOf (s : M → M → ℝ) : ∑ m, weightOf s m = 1 := by
  simp only [weightOf, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ (totalMass_pos s).ne']

/-- At a fixed cell, comparing weights is equivalent to comparing off-diagonal row masses. -/
theorem weightOf_lt_iff (s : M → M → ℝ) (m n : M) :
    weightOf s m < weightOf s n ↔ rowMass s m < rowMass s n :=
  div_lt_div_iff_of_pos_right (totalMass_pos s)

/-- Increasing one or more ratios in a focal row strictly increases its normalized weight,
provided none of its other off-diagonal ratios decreases and competing rows are unchanged. -/
theorem weightOf_lt_of_increase {s t : M → M → ℝ} (m : M)
    (hle : ∀ n, n ≠ m → s m n ≤ t m n) (hlt : ∃ n ≠ m, s m n < t m n)
    (hfix : ∀ p, p ≠ m → ∀ n, n ≠ p → s p n = t p n) : weightOf s m < weightOf t m := by
  have hr : rowMass s m < rowMass t m := by
    obtain ⟨n, hn, hs⟩ := hlt
    exact sum_lt_sum (fun j hj => Real.exp_le_exp.mpr (hle j (mem_erase.mp hj).1))
      ⟨n, mem_erase.mpr ⟨hn, mem_univ _⟩, Real.exp_lt_exp.mpr hs⟩
  have he : ∑ p ∈ univ.erase m, rowMass s p = ∑ p ∈ univ.erase m, rowMass t p := by
    apply sum_congr rfl
    intro p hp
    exact sum_congr rfl fun n hn => congrArg Real.exp (hfix p (mem_erase.mp hp).1 n
      (mem_erase.mp hn).1)
  have hp : 0 < ∑ p ∈ univ.erase m, rowMass t p :=
    sum_pos (fun p _ => rowMass_pos t p) ((erase_nonempty (mem_univ m)).2 univ_nontrivial)
  apply (div_lt_div_iff₀ (totalMass_pos s) (totalMass_pos t)).2
  rw [← sum_erase_add _ (rowMass s) (mem_univ m), ← sum_erase_add _ (rowMass t) (mem_univ m), he]
  rw [mul_add, mul_add, mul_comm (rowMass t m) (rowMass s m), add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_right hr hp

end Weights

/-- With exactly two modalities each row has just one off-diagonal exponential. -/
theorem weightOf_bool (s : Bool → Bool → ℝ) (m : Bool) :
    weightOf s m = Real.exp (s m (!m)) / (Real.exp (s true false) + Real.exp (s false true)) := by
  have h₁ : (univ : Finset Bool).erase true = {false} := by decide
  have h₀ : (univ : Finset Bool).erase false = {true} := by decide
  simp only [weightOf, Fintype.sum_bool]
  cases m <;> simp only [rowMass, h₀, h₁, sum_singleton, Bool.not_true, Bool.not_false]

/-- In the two-modality case a larger prediction ratio gives a larger weight at the same cell. -/
theorem weightOf_false_lt_true_iff (s : Bool → Bool → ℝ) :
    weightOf s false < weightOf s true ↔ s false true < s true false := by
  rw [weightOf_bool, weightOf_bool, div_lt_div_iff_of_pos_right (add_pos (Real.exp_pos _)
    (Real.exp_pos _)), Real.exp_lt_exp]
  rfl

namespace Data

variable [∀ m, NormedSpace ℝ (E m)] [Fintype M] [DecidableEq M] [Nontrivial M] (D : Data M E N k)

/-- Modality `m`'s weight at focal cell `i`, obtained from its within/cross prediction ratios. -/
def modalityWeight (i : Fin (N + 2)) (m : M) : ℝ := weightOf (D.affinityRatio i) m

/-- The directed WNN edge score uses the focal cell's own weights and kernels. -/
def weightedAffinity (i j : Fin (N + 2)) : ℝ :=
  ∑ m, D.modalityWeight i m * D.affinity m i (D.profile m j)

/-- The learned modality weights are strictly between zero and one. -/
theorem modalityWeight_mem_Ioo (i : Fin (N + 2)) (m : M) : D.modalityWeight i m ∈ Set.Ioo 0 1 :=
  weightOf_mem_Ioo _ _

/-- The weights are normalized separately for each cell. -/
theorem sum_modalityWeight (i : Fin (N + 2)) : ∑ m, D.modalityWeight i m = 1 := sum_weightOf _

/-- The WNN score lies between the minimum and maximum modality-specific affinities. -/
theorem weightedAffinity_mem_Icc (i j : Fin (N + 2)) :
    D.weightedAffinity i j ∈ Set.Icc
      (univ.inf' univ_nonempty fun m => D.affinity m i (D.profile m j))
      (univ.sup' univ_nonempty fun m => D.affinity m i (D.profile m j)) := by
  let f := fun m => D.affinity m i (D.profile m j)
  have scale (x : ℝ) : ∑ m, D.modalityWeight i m * x = x := by
    rw [← sum_mul, D.sum_modalityWeight, one_mul]
  constructor
  · calc univ.inf' univ_nonempty f = _ := (scale _).symm
         _ ≤ D.weightedAffinity i j := sum_le_sum fun m hm =>
           mul_le_mul_of_nonneg_left (inf'_le f hm) (D.modalityWeight_mem_Ioo i m).1.le
  · calc D.weightedAffinity i j ≤ _ := sum_le_sum fun m hm =>
           mul_le_mul_of_nonneg_left (le_sup' f hm) (D.modalityWeight_mem_Ioo i m).1.le
         _ = univ.sup' univ_nonempty f := scale _

/-- A normalized positive mixture of modality kernels also belongs to `(0,1]`. -/
theorem weightedAffinity_mem_Ioc (i j : Fin (N + 2)) : D.weightedAffinity i j ∈ Set.Ioc 0 1 := by
  refine ⟨sum_pos (fun m _ => mul_pos (D.modalityWeight_mem_Ioo i m).1
    (D.affinity_mem_Ioc m i _).1) univ_nonempty, ?_⟩
  calc D.weightedAffinity i j ≤ ∑ m, D.modalityWeight i m := sum_le_sum fun m _ =>
         mul_le_of_le_one_right (D.modalityWeight_mem_Ioo i m).1.le (D.affinity_mem_Ioc m i _).2
       _ = 1 := D.sum_modalityWeight i

/-- Every cell has unit WNN similarity to itself, even though it is not its own neighbor. -/
@[simp] theorem weightedAffinity_self (i : Fin (N + 2)) : D.weightedAffinity i i = 1 := by
  simp only [weightedAffinity, affinity_self, mul_one, D.sum_modalityWeight]

end Data

namespace Data

variable (D : Data M E N k) [Fintype M]

/-- The union over modalities of the first 200 non-self neighbors in each ranking (all available
neighbors if fewer). A cell occurring in several rankings is counted only once. -/
def candidates (i : Fin (N + 2)) : Finset (Fin (N + 2)) :=
  univ.biUnion fun m => (univ.filter fun a : Fin (N + 1) => a.val < 200).image
    fun a => (D.rank m i a).val

/-- A cell is a candidate exactly when it occurs at a zero-based rank below 200 in some modality. -/
theorem mem_candidates_iff (i j : Fin (N + 2)) :
    j ∈ D.candidates i ↔ ∃ m a, a.val < 200 ∧ (D.rank m i a).val = j := by
  simp [candidates]

/-- The diagonal similarity is defined, but self-loops are excluded from the WNN graph. -/
@[simp] theorem notMem_candidates_self (i : Fin (N + 2)) : i ∉ D.candidates i := by
  rintro h
  obtain ⟨m, a, _, ha⟩ := (D.mem_candidates_iff i i).mp h
  exact (D.rank m i a).property ha

variable [DecidableEq M] [Nontrivial M] [∀ m, NormedSpace ℝ (E m)]

/-- A possible outgoing neighborhood in the directed WNN graph: exactly `k + 1` candidates
with greatest similarity *from* `i`. Ties at the cutoff allow more than one valid choice. -/
def IsWNNNeighborhood (i : Fin (N + 2)) (s : Finset (Fin (N + 2))) : Prop :=
  s ⊆ D.candidates i ∧ s.card = k + 1 ∧
    ∀ a ∈ s, ∀ b ∈ D.candidates i, b ∉ s → D.weightedAffinity i b ≤ D.weightedAffinity i a

private theorem exists_top {α : Type*} (f : α → ℝ) (q : ℕ) (pool : Finset α)
    (h : q ≤ pool.card) : ∃ s ⊆ pool, s.card = q ∧ ∀ a ∈ s, ∀ b ∈ pool, b ∉ s → f b ≤ f a := by
  classical
  induction q generalizing pool with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ q ih =>
    obtain ⟨x, hx, hmax⟩ := pool.exists_max_image f (card_pos.mp (by omega))
    obtain ⟨s, hs, hc, htop⟩ := ih (pool.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hxs : x ∉ s := fun hmem => notMem_erase _ _ (hs hmem)
    refine ⟨insert x s, insert_subset hx (hs.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hxs, hc]
    · intro a ha b hb hbs
      rcases mem_insert.mp ha with rfl | ha
      · exact hmax b hb
      · exact htop a ha b (mem_erase.mpr ⟨fun hbx => hbs (mem_insert.mpr (.inl hbx)), hb⟩)
          (fun hmem => hbs (mem_insert_of_mem hmem))

/-- A top neighborhood exists exactly when the pool has enough distinct candidates. -/
theorem exists_isWNNNeighborhood_iff (i : Fin (N + 2)) :
    (∃ s, D.IsWNNNeighborhood i s) ↔ k + 1 ≤ (D.candidates i).card := by
  constructor
  · rintro ⟨s, hs, hc, _⟩
    exact hc ▸ card_le_card hs
  · exact exists_top _ _ _

end Data

namespace Data

variable {F : M → Type*} [∀ m, NormedAddCommGroup (F m)] (D : Data M E N k)
variable (e : ∀ m, E m ≃ᵢ F m)

/-- Transport each modality independently by a distance-preserving change of coordinates. The
original rankings still realize the same distances, so their fixed tie choices can be retained. -/
def mapIsometry : Data M F N k where
  profile m i := e m (D.profile m i)
  rank := D.rank
  ordered m i := by simpa only [IsometryEquiv.dist_eq] using D.ordered m i
  enough := D.enough
  bandwidth := D.bandwidth
  bandwidth_gt m i := by simpa only [IsometryEquiv.dist_eq] using D.bandwidth_gt m i
  ε := D.ε
  ε_pos := D.ε_pos

/-- Local connectivity is unchanged by reparameterizing the profile coordinates. -/
@[simp] theorem localConnectivity_mapIsometry (m : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).localConnectivity m i = D.localConnectivity m i := (e m).dist_eq _ _

/-- The modality kernel is invariant when both arguments undergo the same isometry. -/
@[simp] theorem affinity_mapIsometry (m : M) (i : Fin (N + 2)) (y : E m) :
    (D.mapIsometry e).affinity m i (e m y) = D.affinity m i y := by
  simp only [affinity, localConnectivity, mapIsometry, IsometryEquiv.dist_eq]

variable [∀ m, NormedSpace ℝ (E m)] [∀ m, NormedSpace ℝ (F m)]

/-- Euclidean isometries preserve neighborhood averages, including under translations: real
surjective isometries are affine, and the centroid coefficients sum to one. -/
@[simp] theorem prediction_mapIsometry (m n : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).prediction m n i = e m (D.prediction m n i) := by
  let f := (e m).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  exact (univ.map_affineCombination _ _ (sum_centroidWeights_eq_one_of_nonempty ℝ _ univ_nonempty)
    f).symm

/-- The prediction affinities, not just distances between observed cells, are invariant. -/
@[simp] theorem predictionAffinity_mapIsometry (m n : M) (i : Fin (N + 2)) :
    (D.mapIsometry e).predictionAffinity m n i = D.predictionAffinity m n i := by
  simp only [predictionAffinity, prediction_mapIsometry, affinity_mapIsometry]

/-- Coordinate changes preserve the stabilized within/cross ratio. -/
@[simp] theorem affinityRatio_mapIsometry (i : Fin (N + 2)) (m n : M) :
    (D.mapIsometry e).affinityRatio i m n = D.affinityRatio i m n := by
  simp only [affinityRatio, predictionAffinity_mapIsometry]
  rfl

variable [Fintype M] [DecidableEq M] [Nontrivial M]

/-- A separate isometry in every modality preserves all learned weights at every cell. -/
@[simp] theorem modalityWeight_mapIsometry (i : Fin (N + 2)) (m : M) :
    (D.mapIsometry e).modalityWeight i m = D.modalityWeight i m := by
  unfold modalityWeight
  rw [show (D.mapIsometry e).affinityRatio i = D.affinityRatio i from
    funext fun p => funext fun q => D.affinityRatio_mapIsometry e i p q]

/-- The entire directed similarity matrix is invariant, not merely its diagonal or its bounds. -/
@[simp] theorem weightedAffinity_mapIsometry (i j : Fin (N + 2)) :
    (D.mapIsometry e).weightedAffinity i j = D.weightedAffinity i j := by
  unfold weightedAffinity
  exact sum_congr rfl fun m _ => congrArg₂ (· * ·) (D.modalityWeight_mapIsometry e i m)
    (D.affinity_mapIsometry e m i (D.profile m j))

/-- The sets of permissible top neighbors agree after isometry, including when scores tie. -/
theorem isWNNNeighborhood_mapIsometry_iff (i : Fin (N + 2)) (s : Finset (Fin (N + 2))) :
    (D.mapIsometry e).IsWNNNeighborhood i s ↔ D.IsWNNNeighborhood i s := by
  simp only [IsWNNNeighborhood, weightedAffinity_mapIsometry]
  rfl

end Data

end Domains.Biology.Omics.WeightedNearestNeighbor
