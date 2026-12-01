/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KMeans
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cellular neighborhoods from spatial cell-type frequencies

In Schürch et al., *Coordinated Cellular Neighborhoods Orchestrate Antitumoral Immunity at the
Colorectal Cancer Invasive Front*, Cell 182(5), 1341–1359.e19 (2020), STAR Methods,
[“Neighborhood identification”](https://doi.org/10.1016/j.cell.2020.07.005), the ten cells of a
window include the center. Frequencies of 29 labels (including one imaging-artifact label) were
clustered with MiniBatchKMeans into ten groups; the artifact group was subsequently removed.

Here window size, number of types, and number of clusters are separate parameters. Windows may
overlap. A distance tie at the cutoff need not have a unique resolution; different valid windows
can even have different compositions. Points are indexed by cells, so identical feature vectors
retain their multiplicity in the clustering objective. The objective and full-batch Lloyd step
below are mathematical properties of the feature vectors, not a model of the mini-batch solver.
-/

@[expose] public section

namespace Domains.Biology.Omics.CellularNeighborhoods

open Finset
open Cslib.MachineLearning.KMeans

/-- A size-`k` nearest-neighbor window at cell `i` includes `i` itself. No cell outside the
window is strictly closer to `i` than a selected cell. Equality allows either choice at a tie,
including ties between distinct cells with coincident coordinates. -/
structure IsKnnWindow {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X) (i : Fin n)
    (k : ℕ) (W : Finset (Fin n)) : Prop where
  center_mem : i ∈ W
  card_eq : W.card = k
  dist_le : ∀ j ∈ W, ∀ l ∉ W, dist (x i) (x j) ≤ dist (x i) (x l)

/-- The same index sets, with the same choices at ties, are windows after any spatial isometry. -/
theorem isKnnWindow_isometry_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {n : ℕ} (x : Fin n → X) (i : Fin n) (k : ℕ)
    (W : Finset (Fin n)) : IsKnnWindow (f ∘ x) i k W ↔ IsKnnWindow x i k W := by
  constructor <;> intro h <;> refine ⟨h.center_mem, h.card_eq, fun j hj l hl => ?_⟩ <;>
    simpa only [Function.comp_apply, hf.dist_eq] using h.dist_le j hj l hl

/-- A window exists precisely for sizes from one through the number of cells. Starting with the
center, extend a window by a closest remaining cell; no tie-breaking convention is needed. -/
theorem exists_isKnnWindow_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ} (x : Fin n → X)
    (i : Fin n) (k : ℕ) : (∃ W, IsKnnWindow x i k W) ↔ 0 < k ∧ k ≤ n := by
  constructor
  · rintro ⟨W, h⟩
    rw [← h.card_eq]
    exact ⟨card_pos.mpr ⟨_, h.center_mem⟩, by simpa using card_le_univ W⟩
  · rintro ⟨hk, hn⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    clear hk
    induction r with
    | zero =>
      exact ⟨{i}, mem_singleton_self i, card_singleton i, fun j hj l _ => by
        simpa only [mem_singleton.mp hj, dist_self] using dist_nonneg (x := x i) (y := x l)⟩
    | succ r ih =>
      obtain ⟨W, h⟩ := ih (by omega)
      have hrem : Wᶜ.Nonempty := card_pos.mp (by
        rw [card_compl, Fintype.card_fin, h.card_eq]; omega)
      obtain ⟨j, hj, hmin⟩ := exists_min_image Wᶜ (fun l => dist (x i) (x l)) hrem
      refine ⟨insert j W, mem_insert_of_mem h.center_mem, ?_, ?_⟩
      · rw [card_insert_of_notMem (mem_compl.mp hj), h.card_eq]
      · intro a ha b hb
        have hb' := not_or.mp (mt mem_insert.mpr hb)
        rcases mem_insert.mp ha with rfl | ha
        · exact hmin b (mem_compl.mpr hb'.2)
        · exact h.dist_le a ha b hb'.2

/-- The empirical type frequencies in `W`, as a Euclidean feature vector. Dividing by the actual
cardinality makes the feature independent of a chosen window-size parameter. The empty set has
zero feature vector; it is never a valid window. -/
noncomputable def composition {n T : ℕ} (c : Fin n → Fin T) (W : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun t => (W.card : ℝ)⁻¹ * ∑ j ∈ W, if c j = t then 1 else 0

/-- In a size-`k` window the coordinate at type `t` is the type count divided by `k`. -/
theorem IsKnnWindow.composition_apply {X : Type*} [PseudoMetricSpace X] {n T k : ℕ}
    {x : Fin n → X} {i : Fin n} {W : Finset (Fin n)} (h : IsKnnWindow x i k W)
    (c : Fin n → Fin T) (t : Fin T) :
    composition c W t = (1 / (k : ℝ)) * ∑ j ∈ W, if c j = t then 1 else 0 := by
  simp [composition, h.card_eq]

/-- Each cell contributes one count across all types, so a nonempty window has nonnegative
coordinates with total mass one. -/
theorem composition_mem_stdSimplex {n T : ℕ} (c : Fin n → Fin T) {W : Finset (Fin n)}
    (hW : W.Nonempty) : (composition c W).ofLp ∈
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin T) => ⇑p.weights) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  change (∀ _, 0 ≤ _ * ∑ _ ∈ W, _) ∧ ∑ _, _ * ∑ _ ∈ W, _ = 1
  constructor
  · intro t
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)
  · rw [← mul_sum, sum_comm]
    simp [hW.card_pos.ne']

/-- Every type frequency in a nonempty window is in the closed unit interval. -/
theorem composition_apply_mem_Icc {n T : ℕ} (c : Fin n → Fin T) {W : Finset (Fin n)}
    (hW : W.Nonempty) (t : Fin T) : composition c W t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨p, hp⟩ := composition_mem_stdSimplex c hW
  rw [← hp]
  exact ⟨p.nonneg t, p.weights_apply_le_one t⟩

/-- The total frequency across all cell types in a nonempty window is one. -/
theorem sum_composition {n T : ℕ} (c : Fin n → Fin T) {W : Finset (Fin n)}
    (hW : W.Nonempty) : ∑ t, composition c W t = 1 := by
  obtain ⟨p, hp⟩ := composition_mem_stdSimplex c hW
  rw [← hp]
  exact p.total_of_fintype

/-- An isometry preserves exactly the attainable composition vectors at a cell, even when the
cutoff is tied. It need not make two independent tie-breaking choices agree. -/
theorem attainable_compositions_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) {n T : ℕ} (x : Fin n → X) (c : Fin n → Fin T)
    (i : Fin n) (k : ℕ) :
    composition c '' {W | IsKnnWindow (f ∘ x) i k W} =
      composition c '' {W | IsKnnWindow x i k W} := by
  simp only [isKnnWindow_isometry_iff hf]

/-- Relabeling cell types by a permutation permutes the feature coordinates by the same
Euclidean isometry. The coordinate *values* do not change when read at the new labels. -/
theorem composition_relabel {n T : ℕ} (c : Fin n → Fin T) (W : Finset (Fin n))
    (e : Equiv.Perm (Fin T)) : composition (e ∘ c) W =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (composition c W) := by
  ext t
  change _ * ∑ j ∈ W, (if e (c j) = t then (1 : ℝ) else 0) =
    _ * ∑ j ∈ W, (if c j = e.symm t then (1 : ℝ) else 0)
  simp only [e.eq_symm_apply]

/-- The centroid of a set of window compositions has, in each coordinate, the mean of the
corresponding cell-type frequencies. -/
theorem centroid_composition_apply {n T : ℕ} (c : Fin n → Fin T) (W : Fin n → Finset (Fin n))
    (s : Finset (Fin n)) (t : Fin T) :
    centroid (composition c ∘ W) s t = (s.card : ℝ)⁻¹ * ∑ i ∈ s, composition c (W i) t := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) t
  change π ((s.card : ℝ)⁻¹ • ∑ i ∈ s, composition c (W i)) =
    (s.card : ℝ)⁻¹ • ∑ i ∈ s, π (composition c (W i))
  rw [map_smul, map_sum]

/-- The mean local motif of an occupied cluster is itself a probability vector. No such claim
is made for an empty cluster, whose canonical k-means center is zero. -/
theorem centroid_composition_mem_stdSimplex {n T : ℕ} (c : Fin n → Fin T)
    (W : Fin n → Finset (Fin n)) {s : Finset (Fin n)} (hs : s.Nonempty)
    (hW : ∀ i ∈ s, (W i).Nonempty) : (centroid (composition c ∘ W) s).ofLp ∈
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin T) => ⇑p.weights) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, centroid_composition_apply]
  constructor
  · exact fun t => mul_nonneg (by positivity)
      (sum_nonneg fun i hi => (composition_apply_mem_Icc c (hW i hi) t).1)
  · rw [← mul_sum, sum_comm]
    simp [sum_congr rfl (fun i hi => sum_composition c (hW i hi)), hs.card_pos.ne']

/-- The k-means objective on windows is exactly the sum over cell clusters and cell types of
squared frequency deviations. Each cell contributes once, even if windows coincide. -/
theorem cost_composition_eq {n T m : ℕ} (c : Fin n → Fin T) (W : Fin n → Finset (Fin n))
    (a : Fin n → Fin m) (μ : Fin m → EuclideanSpace ℝ (Fin T)) :
    cost (composition c ∘ W) a μ = ∑ r, ∑ i ∈ univ.filter (fun i => a i = r),
      ∑ t, (composition c (W i) t - μ r t) ^ 2 := by
  rw [cost_eq_sum_clusters]
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Function.comp_apply, Real.norm_eq_abs,
    sq_abs]

/-- Simultaneously relabeling the types in every window and center leaves the cost unchanged
for every assignment, not just for an optimal one. -/
theorem cost_composition_relabel {n T m : ℕ} (c : Fin n → Fin T) (W : Fin n → Finset (Fin n))
    (a : Fin n → Fin m) (μ : Fin m → EuclideanSpace ℝ (Fin T)) (e : Equiv.Perm (Fin T)) :
    cost (composition (e ∘ c) ∘ W) a (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e ∘ μ) =
      cost (composition c ∘ W) a μ := by
  simp only [cost, Function.comp_apply, composition_relabel, ← map_sub,
    LinearIsometryEquiv.norm_map]

/-- For a family of valid windows, the centroid update gives simplex centers in occupied
clusters and minimizes cost at fixed assignment. Any nearest reassignment to those centers then
has at most the updated cost. This is a descent statement, not global optimality of Lloyd's run. -/
theorem window_lloyd_update {X : Type*} [PseudoMetricSpace X] {n T k m : ℕ} {x : Fin n → X}
    (c : Fin n → Fin T) {W : Fin n → Finset (Fin n)} (hW : ∀ i, IsKnnWindow x i k (W i))
    (a a' : Fin n → Fin m) (μ : Fin m → EuclideanSpace ℝ (Fin T))
    (ha' : Nearest (composition c ∘ W) (centers (composition c ∘ W) a) a') :
    (∀ i, (centers (composition c ∘ W) a (a i)).ofLp ∈
      Set.range (fun p : Convexity.StdSimplex ℝ (Fin T) => ⇑p.weights)) ∧
    cost (composition c ∘ W) a' (centers (composition c ∘ W) a) ≤
      cost (composition c ∘ W) a (centers (composition c ∘ W) a) ∧
    cost (composition c ∘ W) a (centers (composition c ∘ W) a) ≤ cost (composition c ∘ W) a μ := by
  refine ⟨fun i => ?_, cost_nearest_le ha' a, cost_centers_le _ _ _⟩
  exact centroid_composition_mem_stdSimplex c W ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    (fun j _ => ⟨j, (hW j).center_mem⟩)

/-- An ideal k-means partition of a tissue: each cell `i` supplies the feature of its own
spatial window `W i` and receives the label `a i`. The fibers of `a` are the cellular
neighborhoods, not the individual windows. All `m` groups are occupied; their means minimize
the objective among partitions into `m` groups and all choices of competing centers. -/
structure IsCellularNeighborhoodPartition {X : Type*} [PseudoMetricSpace X] {n T m : ℕ}
    (x : Fin n → X) (c : Fin n → Fin T) (k : ℕ) (W : Fin n → Finset (Fin n))
    (a : Fin n → Fin m) : Prop where
  window : ∀ i, IsKnnWindow x i k (W i)
  occupied : Function.Surjective a
  optimal : ∀ b : Fin n → Fin m, Function.Surjective b → ∀ μ : Fin m → EuclideanSpace ℝ (Fin T),
    cost (composition c ∘ W) a (centers (composition c ∘ W) a) ≤ cost (composition c ∘ W) b μ

/-- For any choice of valid windows and any feasible positive number of groups, a global
minimizing partition exists. There are finitely many assignments, and for each one the
centroids attain its optimal cost. This makes no assertion that Lloyd's algorithm finds it. -/
theorem exists_cellularNeighborhoodPartition {X : Type*} [PseudoMetricSpace X] {n T k m : ℕ}
    {x : Fin n → X} (c : Fin n → Fin T) {W : Fin n → Finset (Fin n)}
    (hW : ∀ i, IsKnnWindow x i k (W i)) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ a : Fin n → Fin m, IsCellularNeighborhoodPartition x c k W a := by
  classical
  let v := composition c ∘ W
  let A := univ.filter (Function.Surjective : (Fin n → Fin m) → Prop)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → Fin m, Function.Surjective b :=
    Function.exists_surjective_iff.mpr ⟨⟨fun _ => ⟨0, hm⟩⟩, ⟨Fin.castLEEmb hmn⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image A (fun a => cost v a (centers v a))
    ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  exact ⟨a, hW, (mem_filter.mp ha).2, fun b hb μ =>
    (hmin b (mem_filter.mpr ⟨mem_univ _, hb⟩)).trans (cost_centers_le v b μ)⟩

end Domains.Biology.Omics.CellularNeighborhoods
