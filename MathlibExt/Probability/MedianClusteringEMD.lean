/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SampleMedianInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A median clustering for one-dimensional earth mover's distance

We consider finitely supported probability distributions on the real line. For a nonempty family,
`medianClustering_spec` realizes the pointwise lower median of the input CDFs, uses only atoms
of the input distributions, and minimizes their total earth mover's distance. This is the
unconstrained median: WeMe's outlier removal, choice of `K`, and projection minimizing the
distance **to the median** among distributions with at most `K` atoms are separate steps.

Source: Dentro et al., “Characterizing genetic intra-tumor heterogeneity across 2,658 human
cancer genomes”, *Cell* 184 (2021), STAR Methods, “Weme (WM – Weighted Median)”,
<https://doi.org/10.1016/j.cell.2021.03.009>.
-/

public section

namespace MathlibExt.Probability.MedianClusteringEMD

open Finset Set MeasureTheory Filter
open MathlibExt.Probability.Statistics.Measurement

noncomputable section

/-- A finite clustering on `ℝ` is a finitely supported mass function `w : ℝ →₀ ℝ` with
`w(t) ≥ 0` for all `t` and `∑ t ∈ w.support, w(t) = 1`. Its locations are exactly its
positive-mass atoms; equality is equality of the distributions. -/
abbrev Clustering := Convexity.StdSimplex ℝ ℝ

/-- For a finite probability distribution `C` on `ℝ`, its CDF is
`F_C(x) = ∑_{t ≤ x} C.weights(t)`, including the mass at `x`. -/
@[expose] def Clustering.cdf (C : Clustering) (x : ℝ) : ℝ :=
  C.weights.sum fun t w => if t ≤ x then w else 0

private theorem cdf_eq_sum_filter (C : Clustering) (x : ℝ) :
    C.cdf x = ∑ t ∈ C.weights.support with t ≤ x, C.weights t := by
  rw [sum_filter]; rfl

/-- Two finitely supported probability distributions `C, D` on `ℝ` are equal exactly when
`F_C(x) = F_D(x)` at every real `x`. -/
theorem Clustering.cdf_eq_iff (C D : Clustering) : C.cdf = D.cdf ↔ C = D := by
  constructor
  · intro h
    apply Convexity.StdSimplex.ext
    apply sub_eq_zero.mp
    by_contra hne
    let δ := C.weights - D.weights
    have hs : δ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let a := δ.support.min' hs
    -- At the first atom where the weights differ, the CDF difference is exactly that weight.
    have ha : δ.sum (fun t w => if t ≤ a then w else 0) = δ a := by
      rw [δ.sum_eq_single a (fun t ht hta => by
        have hmin : a ≤ t := δ.support.min'_le t (Finsupp.mem_support_iff.mpr ht)
        simp [(lt_of_le_of_ne hmin (Ne.symm hta)).not_ge]) (by simp), ite_eq_left le_rfl]
    have hz : δ.sum (fun t w => if t ≤ a then w else 0) = 0 := by
      unfold δ
      rw [Finsupp.sum_sub_index (fun t _ _ => by by_cases ht : t ≤ a <;> simp [ht])]
      exact sub_eq_zero.mpr (congrFun h a)
    exact Finsupp.mem_support_iff.mp (δ.support.min'_mem hs) (ha.symm.trans hz)
  · rintro rfl
    rfl

/-- For a finite probability distribution `C` on `ℝ` and `x ≤ y`, its cumulative masses
satisfy `F_C(x) ≤ F_C(y)`. -/
theorem Clustering.monotone_cdf (C : Clustering) : Monotone C.cdf := by
  intro x y hxy
  rw [cdf_eq_sum_filter, cdf_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (C.weights.support.monotone_filter_right
    fun _ _ ht => ht.trans hxy) fun t _ _ => C.nonneg t

/-- For any finite probability distribution `C` on `ℝ` and `x ∈ ℝ`, `0 ≤ F_C(x) ≤ 1`. -/
theorem Clustering.cdf_mem_Icc (C : Clustering) (x : ℝ) : C.cdf x ∈ Set.Icc 0 1 := by
  rw [cdf_eq_sum_filter]
  refine ⟨sum_nonneg fun t _ => C.nonneg t, ?_⟩
  rw [← C.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => C.nonneg t

/-- If `C` is a finite probability distribution on `ℝ` and `x < t` for every atom `t` of `C`,
then `F_C(x) = 0`. -/
theorem Clustering.cdf_of_lt (C : Clustering) {x : ℝ} (h : ∀ t ∈ C.weights.support, x < t) :
    C.cdf x = 0 := by
  simp [cdf_eq_sum_filter, filter_false_of_mem fun t ht => (h t ht).not_ge]

/-- If `C` is a finite probability distribution on `ℝ` and every atom `t` of `C` satisfies
`t ≤ x`, then `F_C(x) = 1`, including when `x` is its largest atom. -/
theorem Clustering.cdf_of_le (C : Clustering) {x : ℝ} (h : ∀ t ∈ C.weights.support, t ≤ x) :
    C.cdf x = 1 := by
  rw [cdf_eq_sum_filter, filter_eq_self.mpr h]
  exact C.total

/-- For a finite probability distribution `C` on `ℝ`, if `t ≤ x ↔ t ≤ y` for each atom `t`,
then `F_C(x) = F_C(y)`. -/
theorem Clustering.cdf_eq_of_same_cut (C : Clustering) {x y : ℝ}
    (h : ∀ t ∈ C.weights.support, t ≤ x ↔ t ≤ y) : C.cdf x = C.cdf y := by
  rw [cdf_eq_sum_filter, cdf_eq_sum_filter, filter_congr h]

/-- For every finite probability distribution `C` on `ℝ` and every real `x`, its CDF is
right-continuous at `x`: `lim_{y ↓ x} F_C(y) = F_C(x)`. -/
theorem Clustering.continuousWithinAt_cdf (C : Clustering) (x : ℝ) :
    ContinuousWithinAt C.cdf (Set.Ici x) x := by
  apply continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => C.cdf x) _ rfl
  have cuts : ∀ᶠ y in nhdsWithin x (Set.Ici x), ∀ t ∈ C.weights.support, t ≤ y ↔ t ≤ x := by
    apply C.weights.support.eventually_all.mpr
    intro t _
    by_cases h : t ≤ x
    · filter_upwards [self_mem_nhdsWithin (a := x) (s := Set.Ici x)] with y hy
      exact iff_of_true (h.trans hy) h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with y hy
      exact iff_of_false (not_le_of_gt hy) h
  exact cuts.mono fun _ h => C.cdf_eq_of_same_cut h

/-- For finitely supported probability distributions `C` and `D` on `ℝ` with CDFs `F_C` and
`F_D`, the earth mover's distance is `EMD(C, D) = ∫ x, |F_C(x) − F_D(x)| dx`, where the
integral is over the entire real line against Lebesgue measure. -/
@[expose] def emd (C D : Clustering) : ℝ := ∫ x, |C.cdf x - D.cdf x|

/-- For finitely supported probability distributions `C, D` on `ℝ`, the topological closure
of `{x | F_C(x) − F_D(x) ≠ 0}` is compact, where `F_C` and `F_D` are their CDFs. -/
theorem hasCompactSupport_cdf_sub (C D : Clustering) :
    HasCompactSupport (fun x => C.cdf x - D.cdf x) := by
  obtain ⟨a, ha⟩ := (C.weights.support ∪ D.weights.support).exists_ge
  obtain ⟨b, hb⟩ := (C.weights.support ∪ D.weights.support).exists_le
  apply HasCompactSupport.intro' (isCompact_Icc (a := a) (b := b)) isClosed_Icc
  intro x hx
  by_cases h : a ≤ x
  · have hx' : b ≤ x := le_of_lt (lt_of_not_ge fun h' => hx ⟨h, h'⟩)
    rw [C.cdf_of_le fun t ht => (hb t (mem_union_left _ ht)).trans hx',
      D.cdf_of_le fun t ht => (hb t (mem_union_right _ ht)).trans hx', sub_self]
  · have hx' := lt_of_not_ge h
    rw [C.cdf_of_lt fun t ht => hx'.trans_le (ha t (mem_union_left _ ht)),
      D.cdf_of_lt fun t ht => hx'.trans_le (ha t (mem_union_right _ ht)), sub_self]

/-- For finitely supported probability distributions `C, D` on `ℝ` with CDFs `F_C, F_D`,
`x ↦ |F_C(x) − F_D(x)|` is integrable over `ℝ` with respect to Lebesgue measure. -/
theorem integrable_abs_cdf_sub (C D : Clustering) : Integrable (fun x => |C.cdf x - D.cdf x|) := by
  apply Integrable.abs
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
  have h := (C.monotone_cdf.locallyIntegrable (μ := volume)).sub D.monotone_cdf.locallyIntegrable
  exact h.integrableOn_isCompact (hasCompactSupport_cdf_sub C D).isCompact

/-- For any `h : ℝ → ℝ` and real list `[a₀, …, aₘ]`, the left-endpoint rectangle sum is
`∑_{j < m} (a_{j+1} − aⱼ) h(aⱼ)`. It is zero for empty or singleton lists; no ordering
or sign condition is imposed. -/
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

/-- For finitely supported probability distributions `C, D` on `ℝ` with CDFs `F_C, F_D`, if
`a₀ < ⋯ < aₘ` is a grid containing every atom of both distributions, then
`EMD(C, D) = ∑_{j < m} (a_{j+1} − aⱼ) |F_C(aⱼ) − F_D(aⱼ)|`. -/
theorem emd_eq_rectangleSum_of_grid (C D : Clustering) (grid : List ℝ)
    (hs : grid.Pairwise (· < ·)) (hc : ∀ t ∈ C.weights.support, t ∈ grid)
    (hd : ∀ t ∈ D.weights.support, t ∈ grid) :
    emd C D = rectangleSum (fun x => |C.cdf x - D.cdf x|) grid := by
  cases grid with
  | nil =>
    obtain ⟨t, ht⟩ := C.support_weights_nonempty
    exact (List.not_mem_nil (hc t ht)).elim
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

/-- For finitely supported probability distributions `C, D` on `ℝ` with CDFs `F_C, F_D`, let
`a₀ < ⋯ < aₘ` list `supp(C) ∪ supp(D)`. Then
`EMD(C, D) = ∑_{j < m} (a_{j+1} − aⱼ) |F_C(aⱼ) − F_D(aⱼ)|`. -/
theorem emd_eq_rectangleSum (C D : Clustering) :
    emd C D = rectangleSum (fun x => |C.cdf x - D.cdf x|)
      ((C.weights.support ∪ D.weights.support).sort (· ≤ ·)) := by
  apply emd_eq_rectangleSum_of_grid _ _ _
    (C.weights.support ∪ D.weights.support).sortedLT_sort.pairwise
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

/-- For `H = n + 1` finitely supported probability distributions on `ℝ` with CDFs `Fᵢ`,
`medianCDF C x` is the `⌈H/2⌉`-th smallest of the `Fᵢ(x)` at each real `x`: index `n / 2`
counting from zero, not the average of the two central values when `H` is even. -/
@[expose] def medianCDF {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) : ℝ :=
  lowerMedian fun i => (C i).cdf x

/-- For `H ≥ 1` finitely supported probability distributions `Cᵢ` on `ℝ`, their pooled
locations are `⋃ᵢ supp(Cᵢ)`, the real points of positive mass in at least one input. -/
@[expose] def pooledLocations {n : ℕ} (C : Fin (n + 1) → Clustering) : Finset ℝ :=
  univ.biUnion fun i => (C i).weights.support

private def pooledMass {n : ℕ} (C : Fin (n + 1) → Clustering) (s : Finset ℝ) : ℝ :=
  lowerMedian fun i => ∑ t ∈ s, (C i).weights t

private theorem pooledMass_mono {n : ℕ} (C : Fin (n + 1) → Clustering) :
    Monotone (pooledMass C) := by
  intro s t hst
  exact lowerMedian_mono fun i => sum_le_sum_of_subset_of_nonneg hst fun a _ _ => (C i).nonneg a

private theorem pooledMass_empty {n : ℕ} (C : Fin (n + 1) → Clustering) : pooledMass C ∅ = 0 := by
  simp [pooledMass, lowerMedian, orderStatistic]

private theorem support_subset_pooled {n : ℕ} (C : Fin (n + 1) → Clustering) (i : Fin (n + 1)) :
    (C i).weights.support ⊆ pooledLocations C :=
  subset_biUnion_of_mem (fun j => (C j).weights.support) (Finset.mem_univ i)

private theorem pooledMass_all {n : ℕ} (C : Fin (n + 1) → Clustering) :
    pooledMass C (pooledLocations C) = 1 := by
  have hi (i) : ∑ t ∈ pooledLocations C, (C i).weights t = 1 := by
    rw [← (C i).weights.sum_of_support_subset (support_subset_pooled C i) (fun _ w => w) (by simp)]
    exact (C i).total
  simp [pooledMass, hi, lowerMedian, orderStatistic]

private theorem pooledMass_cut {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) :
    pooledMass C ((pooledLocations C).filter (· ≤ x)) = medianCDF C x := by
  apply congrArg lowerMedian
  funext i
  rw [sum_filter, Clustering.cdf, (C i).weights.sum_of_support_subset (support_subset_pooled C i)
    _ (by simp)]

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

/-- For `H ≥ 1` finite probability distributions on `ℝ`, let `F*(x)` be the `⌈H/2⌉`-th
smallest input CDF value at `x` (the lower median). The median distribution assigns mass
`F*(t) − F*(t⁻)` to each atom `t` of the pooled support, and zero elsewhere. -/
def medianClustering {n : ℕ} (C : Fin (n + 1) → Clustering) : Clustering where
  weights := Finsupp.indicator (pooledLocations C) fun t _ =>
    increment (pooledMass C) (pooledLocations C) t
  nonneg t := by
    by_cases h : t ∈ pooledLocations C
    · simpa only [Finsupp.zero_apply, Finsupp.indicator_of_mem h] using increment_nonneg C t
    · simp [Finsupp.indicator_of_notMem h]
  total := by
    rw [Finsupp.sum_indicator_index _ (by simp), sum_increment, pooledMass_empty, pooledMass_all,
      sub_zero]

/-- For `H ≥ 1` finite probability distributions on `ℝ` and any real `x`, the CDF of their
median distribution at `x` is the `⌈H/2⌉`-th smallest input CDF value at `x`. -/
@[simp] theorem cdf_medianClustering {n : ℕ} (C : Fin (n + 1) → Clustering) (x : ℝ) :
    (medianClustering C).cdf x = medianCDF C x := by
  rw [Clustering.cdf, medianClustering, Finsupp.sum_indicator_index _ (by simp), ← sum_filter,
    sum_increment_cut, pooledMass_empty, sub_zero, pooledMass_cut]

/-- For `H ≥ 1` finite probability distributions `Cᵢ` on `ℝ`, the positive-mass atoms of the
median distribution `M` satisfy `supp(M) ⊆ ⋃ᵢ supp(Cᵢ)`. -/
theorem support_medianClustering_subset {n : ℕ} (C : Fin (n + 1) → Clustering) :
    (medianClustering C).weights.support ⊆ pooledLocations C := Finsupp.support_indicator_subset _ _

/-- For `H ≥ 1` finite probability distributions `Cᵢ` on `ℝ`, let `M` have the pointwise
lower-median CDF (rank `⌈H/2⌉`). For every finite probability distribution `G` on `ℝ`,
`∑ᵢ EMD(Cᵢ, M) ≤ ∑ᵢ EMD(Cᵢ, G)`, without any bound on the number of atoms. -/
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

/-- Let `C₁, …, C_H` be `H ≥ 1` finitely supported probability distributions on `ℝ`, with
CDFs `Fᵢ(x) = ∑_{t ≤ x} Cᵢ.weights(t)`. Their unconstrained median distribution `M` satisfies:
* for every `x ∈ ℝ`, `F_M(x)` is the `⌈H/2⌉`-th smallest of `F₁(x), …, F_H(x)`
  (one-based rank; the lower of the two central values for even `H`);
* `supp(M) ⊆ ⋃ᵢ supp(Cᵢ)`, where the support is the set of positive-mass atoms;
* for every finitely supported probability distribution `G` on `ℝ`,
  `∑ᵢ EMD(Cᵢ, M) ≤ ∑ᵢ EMD(Cᵢ, G)`, with `EMD(A, B) = ∫ x, |F_A(x) − F_B(x)| dx`
  for Lebesgue measure. There is no constraint on the number of atoms. -/
theorem medianClustering_spec {n : ℕ} (C : Fin (n + 1) → Clustering) :
    (∀ x : ℝ, (medianClustering C).cdf x =
      orderStatistic (fun i => (C i).cdf x) ⟨n / 2, by omega⟩) ∧
    (medianClustering C).weights.support ⊆ pooledLocations C ∧
    ∀ G : Clustering, (∑ i, emd (C i) (medianClustering C)) ≤ ∑ i, emd (C i) G :=
  ⟨cdf_medianClustering C, support_medianClustering_subset C,
    medianClustering_minimizes_total_emd C⟩

end

end MathlibExt.Probability.MedianClusteringEMD
