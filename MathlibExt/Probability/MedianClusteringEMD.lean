/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SampleMedianInterval
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A median clustering for one-dimensional earth mover's distance

We consider finite probability distributions on the real line. The lower median of their
cumulative distribution functions is again a finite clustering CDF, and minimizes the sum of
the distances to the input distributions. This concerns the *unconstrained* median, not the
subsequent projection onto a prescribed number of locations.

Source: Dentro et al., “Characterizing genetic intra-tumor heterogeneity across 2,658 human
cancer genomes”, *Cell* 184 (2021), STAR Methods, “Weme (WM – Weighted Median)”,
<https://doi.org/10.1016/j.cell.2021.03.009>.
-/

public section

namespace MathlibExt.Probability.MedianClusteringEMD

open Finset Set MeasureTheory Filter
open MathlibExt.Probability.Statistics.Measurement

noncomputable section

/-- A finite set of locations with nonnegative weights of total mass one. Only the values of
`weight` on `locations` are used. Locations of weight zero are permitted. -/
structure Clustering where
  /-- Locations of the atoms. -/
  locations : Finset ℝ
  /-- Weight at each listed location. -/
  weight : ℝ → ℝ
  /-- Listed weights are nonnegative. -/
  nonneg : ∀ t ∈ locations, 0 ≤ weight t
  /-- The listed weights form a probability distribution. -/
  total : ∑ t ∈ locations, weight t = 1

/-- Cumulative mass, including the atom at the argument. -/
@[expose] def Clustering.cdf (C : Clustering) (x : ℝ) : ℝ :=
  ∑ t ∈ C.locations with t ≤ x, C.weight t

/-- The underlying finitely supported probability distribution. Unlisted weights are set to
zero, and listed locations of zero weight do not enter its support. -/
@[expose] def Clustering.toStdSimplex (C : Clustering) : Convexity.StdSimplex ℝ ℝ where
  weights := Finsupp.indicator C.locations fun t _ => C.weight t
  nonneg t := by
    change 0 ≤ Finsupp.indicator C.locations (fun t _ => C.weight t) t
    by_cases h : t ∈ C.locations
    · simpa only [Finsupp.indicator_of_mem h] using C.nonneg t h
    · simp [Finsupp.indicator_of_notMem h]
  total := by rw [Finsupp.sum_indicator_index C.weight (fun _ _ => rfl), C.total]

/-- Taking cumulative masses of the canonical simplex recovers the clustering CDF. -/
theorem Clustering.cdf_toStdSimplex (C : Clustering) (x : ℝ) :
    C.toStdSimplex.weights.sum (fun t w => if t ≤ x then w else 0) = C.cdf x := by
  change (Finsupp.indicator C.locations (fun t _ => C.weight t)).sum _ = _
  rw [Finsupp.sum_indicator_index C.weight (by simp), cdf, sum_filter]

/-- Two finite clusterings have the same CDF exactly when their canonical distributions
agree, independent of zero-weight locations or off-grid values in either presentation. -/
theorem Clustering.cdf_eq_iff_toStdSimplex_eq (C D : Clustering) :
    C.cdf = D.cdf ↔ C.toStdSimplex = D.toStdSimplex := by
  constructor
  · intro h
    apply Convexity.StdSimplex.ext
    apply sub_eq_zero.mp
    by_contra hne
    let δ := C.toStdSimplex.weights - D.toStdSimplex.weights
    have hs : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let a := δ.support.min' hs
    -- At the first atom where the weights differ, the CDF difference is exactly that weight.
    have ha : δ.sum (fun t w => if t ≤ a then w else 0) = δ a := by
      rw [δ.sum_eq_single a (fun t ht hta => by
        have hmin : a ≤ t := δ.support.min'_le t (Finsupp.mem_support_iff.mpr ht)
        simp [(lt_of_le_of_ne hmin (Ne.symm hta)).not_ge]) (by simp), ite_eq_left le_rfl]
    have hz : δ.sum (fun t w => if t ≤ a then w else 0) = 0 := by
      unfold δ
      rw [Finsupp.sum_sub_index (fun t _ _ => by by_cases ht : t ≤ a <;> simp [ht]),
        C.cdf_toStdSimplex, D.cdf_toStdSimplex, congrFun h a, sub_self]
    exact Finsupp.mem_support_iff.mp (δ.support.min'_mem hs) (ha.symm.trans hz)
  · intro h
    funext x
    rw [← C.cdf_toStdSimplex, ← D.cdf_toStdSimplex, h]

theorem Clustering.monotone_cdf (C : Clustering) : Monotone C.cdf := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg (C.locations.monotone_filter_right
    fun _ _ ht => ht.trans hxy) fun t ht _ => C.nonneg t (mem_filter.mp ht).1

theorem Clustering.cdf_mem_Icc (C : Clustering) (x : ℝ) : C.cdf x ∈ Set.Icc 0 1 := by
  refine ⟨sum_nonneg fun t ht => C.nonneg t (mem_filter.mp ht).1, ?_⟩
  rw [← C.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ => C.nonneg t ht

theorem Clustering.cdf_of_lt (C : Clustering) {x : ℝ} (h : ∀ t ∈ C.locations, x < t) :
    C.cdf x = 0 := by
  simp [cdf, filter_false_of_mem fun t ht => (h t ht).not_ge]

theorem Clustering.cdf_of_le (C : Clustering) {x : ℝ} (h : ∀ t ∈ C.locations, t ≤ x) :
    C.cdf x = 1 := by
  simpa [cdf, filter_eq_self.mpr h] using C.total

/-- The CDF is constant whenever the two cuts include the same atoms. -/
theorem Clustering.cdf_eq_of_same_cut (C : Clustering) {x y : ℝ}
    (h : ∀ t ∈ C.locations, t ≤ x ↔ t ≤ y) : C.cdf x = C.cdf y := by
  unfold cdf
  rw [filter_congr h]

theorem Clustering.continuousWithinAt_cdf (C : Clustering) (x : ℝ) :
    ContinuousWithinAt C.cdf (Set.Ici x) x := by
  apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => C.cdf x) _ rfl
  have cuts : ∀ᶠ y in nhdsWithin x (Set.Ici x), ∀ t ∈ C.locations, t ≤ y ↔ t ≤ x := by
    apply C.locations.eventually_all.mpr
    intro t _
    by_cases h : t ≤ x
    · filter_upwards [self_mem_nhdsWithin (a := x) (s := Set.Ici x)] with y hy
      exact iff_of_true (h.trans hy) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with y hy
      exact iff_of_false (not_le_of_gt hy) h
  exact cuts.mono fun _ h => C.cdf_eq_of_same_cut h

/-- In one dimension the earth mover's distance is the area between the two CDFs. -/
@[expose] def emd (C D : Clustering) : ℝ := ∫ x, |C.cdf x - D.cdf x|

/-- Both CDFs have the same tails, so their difference has compact support. -/
theorem hasCompactSupport_cdf_sub (C D : Clustering) :
    HasCompactSupport (fun x => C.cdf x - D.cdf x) := by
  obtain ⟨a, ha⟩ := (C.locations ∪ D.locations).exists_ge
  obtain ⟨b, hb⟩ := (C.locations ∪ D.locations).exists_le
  apply HasCompactSupport.intro' (isCompact_Icc (a := a) (b := b)) isClosed_Icc
  intro x hx
  by_cases h : a ≤ x
  · have hx' : b ≤ x := le_of_lt (lt_of_not_ge fun h' => hx ⟨h, h'⟩)
    rw [C.cdf_of_le fun t ht => (hb t (mem_union_left _ ht)).trans hx',
      D.cdf_of_le fun t ht => (hb t (mem_union_right _ ht)).trans hx', sub_self]
  · have hx' := lt_of_not_ge h
    rw [C.cdf_of_lt fun t ht => hx'.trans_le (ha t (mem_union_left _ ht)),
      D.cdf_of_lt fun t ht => hx'.trans_le (ha t (mem_union_right _ ht)), sub_self]

/-- The EMD integral is finite: restrict the locally integrable difference to its compact
support, then take the absolute value. -/
theorem integrable_abs_cdf_sub (C D : Clustering) : Integrable (fun x => |C.cdf x - D.cdf x|) := by
  apply Integrable.abs
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
  have h := (C.monotone_cdf.locallyIntegrable (μ := volume)).sub D.monotone_cdf.locallyIntegrable
  exact h.integrableOn_isCompact (hasCompactSupport_cdf_sub C D).isCompact

/-- Sum of rectangle areas on consecutive points of a grid, using left-endpoint heights. -/
@[expose] def rectangleSum (height : ℝ → ℝ) : List ℝ → ℝ
  | a :: b :: rest => (b - a) * height a + rectangleSum height (b :: rest)
  | _ => 0

private theorem integral_tail_eq {f : ℝ → ℝ} (hf : Integrable f) (tail : List ℝ) (a : ℝ)
    (hs : (a :: tail).Pairwise (· < ·))
    (hcut : ∀ x y, a ≤ x → a ≤ y → (∀ t ∈ tail, t ≤ x ↔ t ≤ y) → f x = f y)
    (htop : ∀ x, a ≤ x → (∀ t ∈ tail, t ≤ x) → f x = 0) :
    ∫ x in Set.Ici a, f x = rectangleSum f (a :: tail) := by
  induction tail generalizing a with
  | nil =>
    change (∫ x in Set.Ici a, f x) = 0
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun _ => 0)
      (fun x hx => htop x hx (by simp))]
    simp
  | cons b rest ih =>
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    have hab := (ha b (by simp)).le
    have hdis : Disjoint (Set.Ico a b) (Set.Ici b) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy
    rw [← Ico_union_Ici_eq_Ici hab, setIntegral_union hdis measurableSet_Ici
      hf.integrableOn hf.integrableOn]
    rw [setIntegral_congr_fun measurableSet_Ico (g := fun _ => f a) (fun x hx => by
      apply hcut x a hx.1 le_rfl
      intro t ht
      have hb : b ≤ t := by
        rcases List.mem_cons.mp ht with rfl | ht
        · rfl
        · exact ((List.pairwise_cons.mp hs').1 _ ht).le
      exact iff_of_false (not_le_of_gt (hx.2.trans_le hb))
        (not_le_of_gt ((ha b (by simp)).trans_le hb))), setIntegral_const, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
    refine congrArg (_ + ·) (ih b hs' ?_ ?_)
    · intro x y hx hy h
      apply hcut x y (hab.trans hx) (hab.trans hy)
      exact List.forall_mem_cons.mpr ⟨iff_of_true hx hy, h⟩
    · intro x hx h
      exact htop x (hab.trans hx) (List.forall_mem_cons.mpr ⟨hx, h⟩)

/-- Any strictly increasing grid containing all input locations computes EMD exactly.
Extra grid points merely subdivide rectangles. -/
theorem emd_eq_rectangleSum_of_grid (C D : Clustering) (grid : List ℝ)
    (hs : grid.Pairwise (· < ·)) (hc : ∀ t ∈ C.locations, t ∈ grid)
    (hd : ∀ t ∈ D.locations, t ∈ grid) :
    emd C D = rectangleSum (fun x => |C.cdf x - D.cdf x|) grid := by
  cases grid with
  | nil =>
    have hempty : C.locations = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
      List.not_mem_nil (hc t ht)
    simpa [hempty] using C.total
  | cons a tail =>
    have hlo (t : ℝ) (ht : t ∈ a :: tail) : a ≤ t := by
      rcases List.mem_cons.mp ht with rfl | h
      · rfl
      · exact ((List.pairwise_cons.mp hs).1 t h).le
    unfold emd
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici a) (fun x hx => by
      have h : x < a := lt_of_not_ge hx
      rw [C.cdf_of_lt fun t ht => h.trans_le (hlo t (hc t ht)),
        D.cdf_of_lt fun t ht => h.trans_le (hlo t (hd t ht)), sub_self, abs_zero])]
    apply integral_tail_eq (integrable_abs_cdf_sub C D) tail a hs
    · intro x y hx hy h
      have h' : ∀ t ∈ a :: tail, t ≤ x ↔ t ≤ y := List.forall_mem_cons.mpr ⟨iff_of_true hx hy, h⟩
      rw [C.cdf_eq_of_same_cut fun t ht => h' t (hc t ht),
        D.cdf_eq_of_same_cut fun t ht => h' t (hd t ht)]
    · intro x hx h
      have h' : ∀ t ∈ a :: tail, t ≤ x := List.forall_mem_cons.mpr ⟨hx, h⟩
      rw [C.cdf_of_le fun t ht => h' t (hc t ht), D.cdf_of_le fun t ht => h' t (hd t ht),
        sub_self, abs_zero]

/-- The exact finite-interval formula: sort the union of locations and sum the width of each
successive interval times the absolute CDF difference at its left endpoint. -/
theorem emd_eq_rectangleSum (C D : Clustering) :
    emd C D = rectangleSum (fun x => |C.cdf x - D.cdf x|)
      ((C.locations ∪ D.locations).sort (· ≤ ·)) := by
  apply emd_eq_rectangleSum_of_grid _ _ _ (C.locations ∪ D.locations).sortedLT_sort.pairwise
  · exact fun t ht => (mem_sort _).mpr (mem_union_left _ ht)
  · exact fun t ht => (mem_sort _).mpr (mem_union_right _ ht)

private theorem orderStatistic_le_iff {n : ℕ} (v : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    orderStatistic v j ≤ a ↔ j.val < (Finset.univ.filter fun i => v i ≤ a).card := by
  have hc : (Finset.univ.filter fun i => orderStatistic v i ≤ a).card =
      (Finset.univ.filter fun i => v i ≤ a).card :=
    card_equiv (Tuple.sort v) fun i =>
      ⟨fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
  rw [← hc]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_orderStatistic v)).symm

private theorem lowerMedian_mono {n : ℕ} {u v : Fin (n + 1) → ℝ} (h : u ≤ v) :
    lowerMedian u ≤ lowerMedian v := by
  let j : Fin (n + 1) := ⟨n / 2, by omega⟩
  apply (orderStatistic_le_iff u j _).mpr
  have hv := (orderStatistic_le_iff v j (lowerMedian v)).mp le_rfl
  exact hv.trans_le (card_le_card (univ.monotone_filter_right fun i _ hi => (h i).trans hi))

/-- The pointwise lower median CDF, i.e. the order statistic at zero-based index `n / 2`
for `n + 1` input clusterings. In particular this does not average two central values. -/
@[expose] def medianCDF {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) : ℝ :=
  lowerMedian fun i => (C i).cdf x

/-- All locations appearing in any of the input clusterings. -/
@[expose] def pooledLocations {n : ℕ} (C : Fin (n + 1) → Clustering) : Finset ℝ :=
  univ.biUnion fun i => (C i).locations

private def pooledMass {n : ℕ} (C : Fin (n + 1) → Clustering) (s : Finset ℝ) : ℝ :=
  lowerMedian fun i => ∑ t ∈ (C i).locations ∩ s, (C i).weight t

private theorem pooledMass_mono {n : ℕ} (C : Fin (n + 1) → Clustering) :
    Monotone (pooledMass C) := by
  intro s t hst
  apply lowerMedian_mono
  intro i
  exact sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hst) fun a ha _ =>
    (C i).nonneg a (Finset.mem_inter.mp ha).1

private theorem pooledMass_empty {n : ℕ} (C : Fin (n + 1) → Clustering) : pooledMass C ∅ = 0 := by
  simp [pooledMass, lowerMedian, orderStatistic]

private theorem pooledMass_all {n : ℕ} (C : Fin (n + 1) → Clustering) :
    pooledMass C (pooledLocations C) = 1 := by
  have h (i) : (C i).locations ⊆ pooledLocations C :=
    subset_biUnion_of_mem (fun j => (C j).locations) (Finset.mem_univ i)
  have hi (i) := Finset.inter_eq_left.mpr (h i)
  simp [pooledMass, hi, Clustering.total, lowerMedian, orderStatistic]

private theorem pooledMass_cut {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) :
    pooledMass C ((pooledLocations C).filter (· ≤ x)) = medianCDF C x := by
  apply congrArg lowerMedian
  funext i
  apply sum_congr _ fun _ _ => rfl
  ext t
  have h : (C i).locations ⊆ pooledLocations C :=
    subset_biUnion_of_mem (fun j => (C j).locations) (Finset.mem_univ i)
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, h ht.1, ht.2⟩⟩

private def increment (f : Finset ℝ → ℝ) (s : Finset ℝ) (t : ℝ) : ℝ :=
  f (s.filter (· ≤ t)) - f (s.filter (· < t))

private theorem sum_increment (f : Finset ℝ → ℝ) (s : Finset ℝ) :
    ∑ t ∈ s, increment f s t = f s - f ∅ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    rw [sum_insert hn]
    have hmax : increment f (insert a s) a = f (insert a s) - f s := by
      simp [increment, filter_insert, filter_eq_self.mpr ha,
        filter_eq_self.mpr (fun t ht => (ha t ht).le)]
    have hold (t) (ht : t ∈ s) : increment f (insert a s) t = increment f s t := by
      simp [increment, filter_insert, (ha t ht).not_ge, (ha t ht).not_gt]
    rw [hmax, sum_congr rfl hold, ih]
    abel

private theorem sum_increment_cut (f : Finset ℝ → ℝ) (s : Finset ℝ) (x : ℝ) :
    ∑ t ∈ s with t ≤ x, increment f s t = f (s.filter (· ≤ x)) - f ∅ := by
  rw [← sum_increment]
  apply sum_congr rfl
  intro t ht
  have htx := (Finset.mem_filter.mp ht).2
  have cut (p : ℝ → Prop) [DecidablePred p] (hp : ∀ a, p a → a ≤ x) :
      (s.filter (· ≤ x)).filter p = s.filter p := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hp a h.2⟩, h.2⟩⟩
  rw [increment, increment, cut _ (fun _ h => h.trans htx),
    cut _ (fun _ h => h.le.trans htx)]

private theorem increment_nonneg {n : ℕ} (C : Fin (n + 1) → Clustering) (t : ℝ) :
    0 ≤ increment (pooledMass C) (pooledLocations C) t :=
  sub_nonneg.mpr (pooledMass_mono C ((pooledLocations C).monotone_filter_right fun _ _ h => h.le))

/-- Assign to each pooled location the increase of the pointwise median there, retaining
only positive jumps. The increments telescope to one. -/
def medianClustering {n : ℕ} (C : Fin (n + 1) → Clustering) : Clustering where
  locations := (pooledLocations C).filter fun t =>
    0 < increment (pooledMass C) (pooledLocations C) t
  weight := increment (pooledMass C) (pooledLocations C)
  nonneg t _ := increment_nonneg C t
  total := by
    rw [sum_filter_of_ne (fun t _ h => lt_of_le_of_ne (increment_nonneg C t) (Ne.symm h)),
      sum_increment, pooledMass_empty, pooledMass_all, sub_zero]

/-- The realization has exactly the specified pointwise lower median as its CDF. Together
with the laws of `Clustering.cdf`, this gives monotonicity, right continuity and the two tails. -/
@[simp] theorem cdf_medianClustering {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) :
    (medianClustering C).cdf x = medianCDF C x := by
  let s := pooledLocations C
  let w := increment (pooledMass C) s
  change ∑ t ∈ (s.filter fun t => 0 < w t) with t ≤ x, w t = _
  rw [Finset.filter_comm, sum_filter_of_ne (fun t _ h => lt_of_le_of_ne
    (increment_nonneg C t) (Ne.symm h)), sum_increment_cut, pooledMass_empty, sub_zero,
    pooledMass_cut]

/-- Every location of the median belongs to at least one input clustering; no new locations
are introduced. -/
theorem support_medianClustering_subset {n : ℕ} (C : Fin (n + 1) → Clustering) :
    (medianClustering C).locations ⊆ pooledLocations C := filter_subset _ _

/-- Unlike an arbitrary input presentation, the median lists exactly its positive-mass atoms. -/
theorem locations_medianClustering {n : ℕ} (C : Fin (n + 1) → Clustering) :
    (medianClustering C).locations = (medianClustering C).toStdSimplex.weights.support := by
  ext t
  rw [Finsupp.mem_support_iff]
  change t ∈ (medianClustering C).locations ↔
    Finsupp.indicator (medianClustering C).locations
      (fun t _ => (medianClustering C).weight t) t ≠ 0
  by_cases ht : t ∈ (medianClustering C).locations
  · rw [Finsupp.indicator_of_mem ht]
    exact iff_of_true ht (ne_of_gt (Finset.mem_filter.mp ht).2)
  · simp [ht, Finsupp.indicator_of_notMem ht]

/-- The pointwise lower median is a global minimizer of the sum of the one-dimensional earth
mover's distances among all finite clusterings, regardless of their number of locations. -/
theorem medianClustering_minimizes_total_emd {n : ℕ} (C : Fin (n + 1) → Clustering)
    (G : Clustering) : (∑ i, emd (C i) (medianClustering C)) ≤ ∑ i, emd (C i) G := by
  let M := medianClustering C
  have hi (A : Clustering) (i : Fin (n + 1)) (_ : i ∈ Finset.univ) :=
    integrable_abs_cdf_sub (C i) A
  unfold emd
  rw [← integral_finsetSum Finset.univ (hi M), ← integral_finsetSum Finset.univ (hi G)]
  apply integral_mono (integrable_finsetSum _ (hi M)) (integrable_finsetSum _ (hi G))
  intro x
  let v (i : Fin (n + 1)) := (C i).cdf x
  have hm : lowerMedian v ≤ upperMedian v :=
    monotone_orderStatistic v (show (⟨n / 2, by omega⟩ : Fin (n + 1)) ≤
      ⟨(n + 1) / 2, by omega⟩ from Nat.div_le_div_right (Nat.le_succ n))
  change (∑ i, |(C i).cdf x - (medianClustering C).cdf x|) ≤ ∑ i, |(C i).cdf x - G.cdf x|
  rw [cdf_medianClustering]
  exact (MetaMathlibExt.forall_sum_abs_sub_le_iff_mem_median_interval v _).mpr
    ⟨le_rfl, hm⟩ (G.cdf x)

end

end MathlibExt.Probability.MedianClusteringEMD
