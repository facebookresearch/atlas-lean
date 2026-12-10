/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers


/-!
# Fréchet means on spiders

Defines finite spiders, their folded coordinates, squared-distance objectives, and the
central limit and stickiness statement for their Fréchet means.

## References

* C. Shen, V. Patrangenaru and R. Moore, "A Phylogenetic Trees Analysis of SARS-CoV-2"
  (2021), Section 3, Theorem 2 and Corollary 3, https://doi.org/10.48550/arXiv.2106.06918.
* T. Hotz et al., "Sticky central limit theorems on open books", Ann. Appl. Probab. 23 (2013),
  2238–2258, Proposition 5.6 and the partly sticky CLT, https://doi.org/10.1214/12-AAP899.
-/

@[expose] public section

namespace WantedExt.Biology.SpiderFrechetMeanWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal

/-- A finite spider has one origin and positive-radius points on its labeled legs. -/
abbrev Spider (p : ℕ) := Unit ⊕ (Fin p × {r : ℝ // 0 < r})

def origin (p : ℕ) : Spider p := Sum.inl ()

def radius {p : ℕ} : Spider p → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => x.2.val

/-- The open leg; adjoining `origin p` gives its closed half-line. -/
def leg {p : ℕ} (a : Fin p) : Set (Spider p) :=
  {x | ∃ r : {r : ℝ // 0 < r}, x = Sum.inr (a, r)}

def intrinsicDist {p : ℕ} : Spider p → Spider p → ℝ
  | Sum.inl _, y => radius y
  | x, Sum.inl _ => radius x
  | Sum.inr x, Sum.inr y =>
      if x.1 = y.1 then |x.2.val - y.2.val| else x.2.val + y.2.val

def fold {p : ℕ} (a : Fin p) : Spider p → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => if x.1 = a then x.2.val else -x.2.val

noncomputable def populationObjective {p : ℕ} (Q : Measure (Spider p))
    (x : Spider p) : ℝ :=
  ∫ y, intrinsicDist x y ^ 2 ∂Q

noncomputable def sampleObjective {p : ℕ} (n : ℕ) (ω : ℕ → Spider p)
    (x : Spider p) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, intrinsicDist x (ω i) ^ 2

def IsUniqueMinimizer {S : Type*} (F : S → ℝ) (x : S) : Prop :=
  (∀ y, F x ≤ F y) ∧ ∀ y, F y = F x → y = x

noncomputable def imbalance {p : ℕ} (w ν : Fin p → ℝ) (a : Fin p) : ℝ :=
  w a * ν a - ∑ b ∈ Finset.univ.erase a, w b * ν b

private theorem radius_nonneg {p : ℕ} (x : Spider p) : 0 ≤ radius x := by
  cases x with
  | inl u => simp [radius]
  | inr x => exact le_of_lt x.2.property

private theorem fold_sq {p : ℕ} (a : Fin p) (x : Spider p) :
    fold a x ^ 2 = radius x ^ 2 := by
  cases x with
  | inl u => simp [fold, radius]
  | inr x => simp only [fold, radius]; split_ifs <;> ring

private theorem abs_fold {p : ℕ} (a : Fin p) (x : Spider p) :
    |fold a x| = radius x := by
  cases x with
  | inl u => simp [fold, radius]
  | inr x => simp only [fold, radius]; split_ifs <;> simp [abs_of_pos x.2.property]

private theorem measurable_radius (p : ℕ) : Measurable (@radius p) := by
  apply measurable_fun_sum
  · exact measurable_const
  · exact measurable_subtype_coe.comp measurable_snd

private theorem measurable_fold {p : ℕ} (a : Fin p) : Measurable (fold a) := by
  apply measurable_fun_sum
  · exact measurable_const
  · exact Measurable.ite
      ((measurableSet_singleton a).preimage measurable_fst)
      (measurable_subtype_coe.comp measurable_snd)
      (measurable_subtype_coe.comp measurable_snd).neg

private theorem mem_leg_inr {p : ℕ} (a : Fin p) (x : Fin p × {r : ℝ // 0 < r}) :
    Sum.inr x ∈ leg a ↔ x.1 = a := by
  rcases x with ⟨b, r⟩
  simp [leg, eq_comm]

private theorem measurable_leg {p : ℕ} (a : Fin p) : MeasurableSet (leg a) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · have h : Sum.inl ⁻¹' leg a = (∅ : Set Unit) := by ext x; simp [leg]
    rw [h]
    exact MeasurableSet.empty
  · have h : Sum.inr ⁻¹' leg a = Prod.fst ⁻¹' {a} := by
      ext x
      exact mem_leg_inr a x
    rw [h]
    exact (measurableSet_singleton a).preimage measurable_fst

private theorem integrable_radius {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q) :
    Integrable radius Q := by
  exact ((memLp_two_iff_integrable_sq (measurable_radius p).aestronglyMeasurable).mpr
    h_second).integrable (by norm_num)

private theorem integrable_fold {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (a : Fin p) : Integrable (fold a) Q := by
  apply (integrable_radius Q h_second).mono (measurable_fold a).aestronglyMeasurable
  filter_upwards with x
  simp [Real.norm_eq_abs, abs_fold, abs_of_nonneg (radius_nonneg x)]

private theorem radius_eq_sum_indicators {p : ℕ} (x : Spider p) :
    radius x = ∑ a : Fin p, (leg a).indicator radius x := by
  classical
  cases x with
  | inl u => simp [radius, leg]
  | inr x =>
    simp only [radius]
    symm
    rw [Finset.sum_eq_single x.1]
    · simp [Set.indicator, mem_leg_inr, radius]
    · intro b _ hne
      simp [Set.indicator, mem_leg_inr, Ne.symm hne]
    · simp

private theorem fold_eq_indicator {p : ℕ} (a : Fin p) (x : Spider p) :
    fold a x = 2 * (leg a).indicator radius x - radius x := by
  classical
  cases x with
  | inl u => simp [fold, radius, leg]
  | inr x =>
    simp only [fold, radius, Set.indicator, mem_leg_inr]
    split_ifs <;> ring

private theorem integral_fold {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (w ν : Fin p → ℝ) (h_leg_mean : ∀ a, ∫ x in leg a, radius x ∂Q = w a * ν a)
    (a : Fin p) : (∫ x, fold a x ∂Q) = imbalance w ν a := by
  have hr := integrable_radius Q h_second
  have hi (b : Fin p) : Integrable ((leg b).indicator radius) Q :=
    hr.indicator (measurable_leg b)
  have htotal : (∫ x, radius x ∂Q) = ∑ b, w b * ν b := by
    simp_rw [radius_eq_sum_indicators]
    rw [integral_finsetSum]
    · simp_rw [integral_indicator (measurable_leg _), h_leg_mean]
    · exact fun b _ => hi b
  simp_rw [fold_eq_indicator]
  rw [integral_sub ((hi a).const_mul 2) hr, integral_const_mul,
    integral_indicator (measurable_leg a), h_leg_mean a, htotal]
  have hsum := Finset.sum_erase_add Finset.univ (fun b => w b * ν b)
    (Finset.mem_univ a)
  unfold imbalance
  linarith

private theorem distance_origin {p : ℕ} (x : Spider p) :
    intrinsicDist x (origin p) = radius x := by
  cases x <;> simp [origin, intrinsicDist, radius]

private theorem distance_sq {p : ℕ} (a : Fin p) (r : {r : ℝ // 0 < r})
    (x : Spider p) :
    intrinsicDist (Sum.inr (a, r)) x ^ 2 = radius x ^ 2 + r.val ^ 2 - 2 * r.val * fold a x := by
  cases x with
  | inl u => simp [intrinsicDist, radius, fold]
  | inr x =>
    simp only [intrinsicDist, radius, fold]
    by_cases h : a = x.1
    · simp [h, sq_abs]; ring
    · simp [h, Ne.symm h]; ring

private theorem population_quadratic {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (a : Fin p) (r : {r : ℝ // 0 < r}) :
    populationObjective Q (Sum.inr (a, r)) = populationObjective Q (origin p) +
      r.val ^ 2 - 2 * r.val * (∫ x, fold a x ∂Q) := by
  unfold populationObjective
  simp_rw [distance_sq]
  have hi : Integrable (fun x : Spider p => radius x ^ 2 + r.val ^ 2) Q :=
    h_second.add (integrable_const _)
  rw [integral_sub hi
    ((integrable_fold Q h_second a).const_mul _),
    integral_add h_second (integrable_const (r.val ^ 2)),
    integral_const_mul]
  simp [origin, intrinsicDist, integral_const]

private theorem folds_add_nonpos {p : ℕ} (a b : Fin p) (hab : a ≠ b) (x : Spider p) :
    fold a x + fold b x ≤ 0 := by
  cases x with
  | inl u => simp [fold]
  | inr x =>
    simp only [fold]
    by_cases ha : x.1 = a
    · simp [ha, hab]
    · by_cases hb : x.1 = b
      · simp [hb, Ne.symm hab]
      · simp only [ite_eq_right ha, ite_eq_right hb]
        linarith [x.2.property]

private theorem average_folds_add_nonpos {p : ℕ} (n : ℕ) (ω : ℕ → Spider p)
    (a b : Fin p) (hab : a ≠ b) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i) +
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i) ≤ 0 := by
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonpos (fun i _ => folds_add_nonpos a b hab (ω i)))

private theorem population_folds_add_nonpos {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (a b : Fin p) (hab : a ≠ b) :
    (∫ x, fold a x ∂Q) + (∫ x, fold b x ∂Q) ≤ 0 := by
  rw [← integral_add (integrable_fold Q h_second a) (integrable_fold Q h_second b)]
  exact integral_nonpos_of_ae (Filter.Eventually.of_forall (folds_add_nonpos a b hab))

private noncomputable def center (p : ℕ) (t : Fin p → ℝ) : Spider p :=
  if h : ∃ a, 0 < t a then
    Sum.inr (Classical.choose h, ⟨t (Classical.choose h), Classical.choose_spec h⟩)
  else origin p

private theorem unique_minimizer_center {p : ℕ} (F : Spider p → ℝ) (t : Fin p → ℝ)
    (h_pair : ∀ a b, a ≠ b → t a + t b ≤ 0)
    (h_quad : ∀ a r, F (Sum.inr (a, r)) = F (origin p) + r.val ^ 2 - 2 * r.val * t a) :
    IsUniqueMinimizer F (center p t) := by
  classical
  unfold center
  split_ifs with h
  · let a := Classical.choose h
    have ha : 0 < t a := Classical.choose_spec h
    have hc := h_quad a ⟨t a, ha⟩
    change IsUniqueMinimizer F (Sum.inr (a, ⟨t a, ha⟩))
    constructor
    · intro y
      cases y with
      | inl u => cases u; change F (Sum.inr (a, ⟨t a, ha⟩)) ≤ F (origin p); nlinarith
      | inr y =>
        rw [h_quad y.1 y.2, hc]
        by_cases hy : y.1 = a
        · rw [hy]
          nlinarith [sq_nonneg (y.2.val - t a)]
        · have hp := h_pair a y.1 (Ne.symm hy)
          nlinarith [y.2.property, sq_nonneg y.2.val]
    · intro y hy
      cases y with
      | inl u => cases u; change F (origin p) = F (Sum.inr (a, ⟨t a, ha⟩)) at hy; nlinarith
      | inr y =>
        have he := h_quad y.1 y.2
        have hleg : y.1 = a := by
          by_contra hne
          have hp := h_pair a y.1 (Ne.symm hne)
          nlinarith [y.2.property, sq_nonneg y.2.val]
        have hr : y.2.val = t a := by
          rw [h_quad y.1 y.2, hc, hleg] at hy
          nlinarith [sq_nonneg (y.2.val - t a)]
        apply congrArg Sum.inr
        apply Prod.ext hleg
        exact Subtype.ext hr
  · have ht (a : Fin p) : t a ≤ 0 := le_of_not_gt (fun ha => h ⟨a, ha⟩)
    constructor
    · intro y
      cases y with
      | inl u => cases u; exact le_rfl
      | inr y => rw [h_quad y.1 y.2]; nlinarith [y.2.property, ht y.1, sq_nonneg y.2.val]
    · intro y hy
      cases y with
      | inl u => cases u; rfl
      | inr y => rw [h_quad y.1 y.2] at hy; nlinarith [y.2.property, ht y.1]

private theorem population_minimizer {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q) :
    IsUniqueMinimizer (populationObjective Q) (center p (fun a => ∫ x, fold a x ∂Q)) := by
  exact unique_minimizer_center _ _ (population_folds_add_nonpos Q h_second)
    (population_quadratic Q h_second)

private theorem sample_quadratic {p : ℕ} (n : ℕ) (hn : 0 < n) (ω : ℕ → Spider p)
    (a : Fin p) (r : {r : ℝ // 0 < r}) :
    sampleObjective n ω (Sum.inr (a, r)) = sampleObjective n ω (origin p) + r.val ^ 2 -
      2 * r.val * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) := by
  unfold sampleObjective
  simp_rw [distance_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    origin, intrinsicDist]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp

private theorem sample_minimizer {p : ℕ} (n : ℕ) (hn : 0 < n) (ω : ℕ → Spider p) :
    IsUniqueMinimizer (sampleObjective n ω)
      (center p (fun a => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i))) := by
  apply unique_minimizer_center
  · exact average_folds_add_nonpos n ω
  · exact sample_quadratic n hn ω

private theorem center_of_pos {p : ℕ} (t : Fin p → ℝ)
    (h_pair : ∀ a b, a ≠ b → t a + t b ≤ 0) (a : Fin p) (ha : 0 < t a) :
    center p t = Sum.inr (a, ⟨t a, ha⟩) := by
  classical
  have h : ∃ b, 0 < t b := ⟨a, ha⟩
  have he : Classical.choose h = a := by
    by_contra hne
    have hp := h_pair (Classical.choose h) a hne
    have hc := Classical.choose_spec h
    linarith
  simp [center, h, he]

private theorem center_of_nonpos {p : ℕ} (t : Fin p → ℝ) (ht : ∀ a, t a ≤ 0) :
    center p t = origin p := by
  have h : ¬∃ a, 0 < t a := by rintro ⟨a, ha⟩; exact not_lt_of_ge (ht a) ha
  simp [center, h]

private noncomputable def ray {p : ℕ} (a : Fin p) (r : ℝ) : Spider p :=
  if h : 0 < r then Sum.inr (a, ⟨r, h⟩) else origin p

private theorem measurable_ray {p : ℕ} (a : Fin p) : Measurable (ray a) := by
  unfold ray
  apply Measurable.dite (s := Set.Ioi (0 : ℝ))
    (f := fun r => Sum.inr (a, ⟨r.val, r.property⟩)) (g := fun _ => origin p)
  · exact measurable_inr.comp (measurable_const.prodMk
      (measurable_subtype_coe.subtype_mk (h := fun r => r.property)))
  · exact measurable_const
  · exact measurableSet_Ioi

private theorem measurable_center {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (T : Ω → Fin p → ℝ) (hT : ∀ a, Measurable (fun ω => T ω a))
    (h_pair : ∀ ω a b, a ≠ b → T ω a + T ω b ≤ 0) :
    Measurable (fun ω => center p (T ω)) := by
  classical
  let sets : Option (Fin p) → Set Ω
    | none => {ω | ∀ a, T ω a ≤ 0}
    | some a => {ω | 0 < T ω a}
  let functions : Option (Fin p) → Ω → Spider p
    | none => fun _ => origin p
    | some a => fun ω => ray a (T ω a)
  have hs (i : Option (Fin p)) : MeasurableSet (sets i) := by
    cases i with
    | none =>
      have he : sets none = ⋂ a, {ω | T ω a ≤ 0} := by ext ω; simp [sets]
      rw [he]
      exact MeasurableSet.iInter (fun a => measurableSet_le (hT a) measurable_const)
    | some a => exact measurableSet_lt measurable_const (hT a)
  have hf (i : Option (Fin p)) : Measurable (functions i) := by
    cases i with
    | none => exact measurable_const
    | some a => exact (measurable_ray a).comp (hT a)
  have hp : Pairwise (fun i j => Set.EqOn (functions i) (functions j) (sets i ∩ sets j)) := by
    intro i j hij ω hω
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some a => exact False.elim (not_lt_of_ge (hω.1 a) hω.2)
    | some a =>
      cases j with
      | none => exact False.elim (not_lt_of_ge (hω.2 a) hω.1)
      | some b =>
        have hab : a ≠ b := fun hab => hij (congrArg Option.some hab)
        have h := h_pair ω a b hab
        change 0 < T ω a ∧ 0 < T ω b at hω
        linarith [hω.1, hω.2]
  obtain ⟨f, hfm, hfe⟩ := exists_measurable_piecewise sets hs functions hf hp
  have he : f = (fun ω => center p (T ω)) := by
    funext ω
    by_cases h : ∃ a, 0 < T ω a
    · obtain ⟨a, ha⟩ := h
      rw [hfe (some a) ha, center_of_pos (T ω) (h_pair ω) a ha]
      exact dite_eq_left ha
    · have ht : ∀ a, T ω a ≤ 0 := fun a => le_of_not_gt (fun ha => h ⟨a, ha⟩)
      rw [hfe none ht, center_of_nonpos (T ω) ht]
  rw [← he]
  exact hfm

private theorem measurable_average {p : ℕ} (a : Fin p) (n : ℕ) :
    Measurable (fun ω : ℕ → Spider p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) := by
  exact (Finset.measurable_sum (Finset.range n)
    (fun i _ => (measurable_fold a).comp (measurable_pi_apply i))).const_mul _

private theorem measurable_sample_center {p : ℕ} (n : ℕ) :
    Measurable (fun ω : ℕ → Spider p =>
      center p (fun a => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i))) := by
  apply measurable_center
  · exact fun a => measurable_average a n
  · exact fun ω => average_folds_add_nonpos n ω

private theorem measurable_origin (p : ℕ) : MeasurableSet ({origin p} : Set (Spider p)) := by
  have he : ({origin p} : Set (Spider p)) = Set.range Sum.inl := by
    ext x
    cases x with
    | inl u => cases u; simp [origin]
    | inr x => simp [origin]
  rw [he]
  exact measurableSet_range_inl

private theorem positive_second_moment {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_origin : Q {origin p} = 0)
    (h_second : Integrable (fun x => radius x ^ 2) Q) (a : Fin p) :
    0 < ∫ x, fold a x ^ 2 ∂Q := by
  simp_rw [fold_sq]
  apply (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg (radius x))) h_second).mpr
  have hs : Function.support (fun x : Spider p => radius x ^ 2) = {origin p}ᶜ := by
    ext x
    cases x with
    | inl u => cases u; simp [Function.mem_support, radius, origin]
    | inr x => simp [Function.mem_support, radius, origin, ne_of_gt x.2.property]
  rw [hs, measure_compl (measurable_origin p) (measure_ne_top Q _),
    h_origin, measure_univ, tsub_zero]
  exact zero_lt_one

private theorem averages_tendsto {p : ℕ} (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (h_second : Integrable (fun x => radius x ^ 2) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q), ∀ a : Fin p,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) atTop
        (𝓝 (∫ x, fold a x ∂Q)) := by
  exact ae_all_iff.mpr (fun a =>
    MathlibExt.Dynamics.Ergodic.BernoulliLawOfLargeNumbers.tendsto_average_coordinates_ae
      Q (integrable_fold Q h_second a))

private theorem eventually_positive_center {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (a : Fin p) (ha : 0 < ∫ x, fold a x ∂Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q), ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      center p (fun b => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i)) ∈ leg a := by
  filter_upwards [averages_tendsto Q h_second] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hω a).eventually (Ioi_mem_nhds ha))
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), ?_⟩
  intro n hn
  have hp := hN n (le_trans (le_max_left N 1) hn)
  rw [center_of_pos _ ?_ a hp]
  · exact ⟨_, rfl⟩
  · exact average_folds_add_nonpos n ω

private theorem eventually_critical_center {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (a : Fin p) (ha : ∀ b, b ≠ a → (∫ x, fold b x ∂Q) < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q), ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      center p (fun b => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i)) ∈ leg a ∨
      center p (fun b => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i)) = origin p := by
  filter_upwards [averages_tendsto Q h_second] with ω hω
  have he : ∀ b, ∀ᶠ n : ℕ in atTop, b ≠ a →
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i) < 0 := by
    intro b
    by_cases hb : b = a
    · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hb))
    · exact ((hω b).eventually (Iio_mem_nhds (ha b hb))).mono (fun n hn _ => hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr he)
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), ?_⟩
  intro n hn
  have ht := hN n (le_trans (le_max_left N 1) hn)
  by_cases hp : 0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)
  · left
    rw [center_of_pos _ ?_ a hp]
    · exact ⟨_, rfl⟩
    · exact average_folds_add_nonpos n ω
  · right
    apply center_of_nonpos
    intro b
    by_cases hb : b = a
    · subst b; exact le_of_not_gt hp
    · exact le_of_lt (ht b hb)

private theorem eventually_sticky_center {p : ℕ} (Q : Measure (Spider p))
    [IsProbabilityMeasure Q] (h_second : Integrable (fun x => radius x ^ 2) Q)
    (ha : ∀ a, (∫ x, fold a x ∂Q) < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q), ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
      center p (fun a => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) = origin p := by
  filter_upwards [averages_tendsto Q h_second] with ω hω
  have he : ∀ a, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i) < 0 :=
    fun a => (hω a).eventually (Iio_mem_nhds (ha a))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr he)
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), ?_⟩
  intro n hn
  apply center_of_nonpos
  exact fun a => le_of_lt (hN n (le_trans (le_max_left N 1) hn) a)

private theorem gaussianReal_Iic_zero (v : NNReal) (hv : v ≠ 0) :
    gaussianReal 0 v (Set.Iic 0) = (1 / 2 : ℝ≥0∞) := by
  let G := gaussianReal 0 v
  let : NullSingletonClass G := nullSingletonClass_gaussianReal hv
  have hr : G (Set.Iic 0) = G (Set.Ici 0) := by
    have h := congrArg (fun m : Measure ℝ => m (Set.Iic 0))
      (gaussianReal_map_neg (μ := 0) (v := v))
    rw [Measure.map_apply measurable_neg measurableSet_Iic] at h
    have he : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by ext x; simp
    rw [he, neg_zero] at h
    exact h.symm
  have hu : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    exact le_total x 0
  have hi : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => by simp [h]⟩
  have hc := measure_union_add_inter (μ := G) (t := Set.Ici (0 : ℝ)) (Set.Iic 0) measurableSet_Ici
  rw [hu, hi, measure_univ, measure_singleton, add_zero, ← hr] at hc
  have hreal := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top G _) (measure_ne_top G _)] at hreal
  have hhalf : G (Set.Iic 0) = (1 / 2 : ℝ≥0∞) := by
    have heq : (G (Set.Iic 0)).toReal = (1 / 2 : ℝ) := by linarith
    have heq' : (G (Set.Iic 0)).toReal = (1 / 2 : ℝ≥0∞).toReal := by simpa using heq
    rcases (ENNReal.toReal_eq_toReal_iff _ _).mp heq' with he | ⟨_, he⟩ | ⟨he, _⟩
    · exact he
    · norm_num at he
    · exact False.elim ((measure_ne_top G _) he)
  exact hhalf

private theorem gaussian_positive_part_atom (v : NNReal) (hv : v ≠ 0) :
    ((gaussianReal 0 v).map (fun z => max z 0)) {0} = (1 / 2 : ℝ≥0∞) := by
  have hm : Measurable (fun z : ℝ => max z 0) := measurable_id.max measurable_const
  rw [Measure.map_apply hm (measurableSet_singleton 0)]
  have he : (fun z : ℝ => max z 0) ⁻¹' {0} = Set.Iic 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
    exact ⟨fun h => le_trans (le_max_left x 0) h.le,
      fun h => max_eq_right h⟩
  rw [he]
  exact gaussianReal_Iic_zero v hv

private theorem normalized_average (n : ℕ) (s m : ℝ) :
    Real.sqrt n * ((n : ℝ)⁻¹ * s - m) = (Real.sqrt n)⁻¹ * (s - n * m) := by
  by_cases hn : n = 0
  · subst n; simp
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsn : Real.sqrt n ≠ 0 := by positivity
  field_simp
  rw [hs]

private theorem folded_identDistrib {p : ℕ} (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (a : Fin p) (k : ℕ) :
    IdentDistrib (fun ω : ℕ → Spider p => fold a (ω k)) (fold a)
      (Measure.infinitePi fun _ : ℕ => Q) Q := by
  refine ⟨((measurable_fold a).comp (measurable_pi_apply k)).aemeasurable,
    (measurable_fold a).aemeasurable, ?_⟩
  change Measure.map (fold a ∘ Function.eval k) (Measure.infinitePi fun _ : ℕ => Q) = _
  rw [← Measure.map_map (measurable_fold a) (measurable_pi_apply k), Measure.infinitePi_map_eval]

private theorem folded_clt {p : ℕ} (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (h_second : Integrable (fun x => radius x ^ 2) Q) (a : Fin p) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n *
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i) - ∫ x, fold a x ∂Q))
      atTop id (fun _ => Measure.infinitePi fun _ : ℕ => Q)
      (gaussianReal 0 (variance (fold a) Q).toNNReal) := by
  have hm : MemLp (fold a) 2 Q :=
    (memLp_two_iff_integrable_sq (measurable_fold a).aestronglyMeasurable).mpr
      (by simpa only [fold_sq] using h_second)
  have hx := folded_identDistrib Q a 0
  have hY : HasLaw id (gaussianReal 0 (variance (fold a) Q).toNNReal)
      (gaussianReal 0 (variance (fold a) Q).toNNReal) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  rw [← hx.variance_eq] at hY
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun (k : ℕ) (ω : ℕ → Spider p) => fold a (ω k))
    (P := Measure.infinitePi fun _ : ℕ => Q) (Y := id) hY (hx.memLp_iff.mpr hm)
    (iIndepFun_infinitePi (X := fun _ : ℕ => fold a) (fun _ => measurable_fold a))
    (fun k => (folded_identDistrib Q a k).trans hx.symm)
  simpa only [normalized_average, hx.integral_eq, hx.variance_eq] using h

private theorem transfer_distribution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Measure ℝ) [IsProbabilityMeasure G]
    (Z : ℝ → ℝ) (X Y : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hc : TendstoInDistribution X atTop Z (fun _ => P) G)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y n ω) :
    TendstoInDistribution Y atTop Z (fun _ => P) G := by
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y Z hc
  · apply tendstoInMeasure_of_tendsto_ae
    · exact fun n => ((hY n).sub (hX n)).aestronglyMeasurable
    · filter_upwards [he] with ω hω
      apply tendsto_const_nhds.congr'
      exact hω.mono (fun n hn => by simp [Pi.sub_apply, hn])
  · exact fun n => (hY n).aemeasurable

private theorem fold_center_of_pos {p : ℕ} (t : Fin p → ℝ)
    (h_pair : ∀ a b, a ≠ b → t a + t b ≤ 0) (a : Fin p) (ha : 0 < t a) :
    fold a (center p t) = t a := by
  rw [center_of_pos t h_pair a ha]
  simp [fold]

private theorem fold_center_of_others_nonpos {p : ℕ} (t : Fin p → ℝ)
    (h_pair : ∀ a b, a ≠ b → t a + t b ≤ 0) (a : Fin p)
    (ht : ∀ b, b ≠ a → t b ≤ 0) : fold a (center p t) = max (t a) 0 := by
  by_cases ha : 0 < t a
  · rw [fold_center_of_pos t h_pair a ha, max_eq_left (le_of_lt ha)]
  · have hzero : center p t = origin p := by
      apply center_of_nonpos
      intro b
      by_cases hb : b = a
      · subst b; exact le_of_not_gt ha
      · exact ht b hb
    rw [hzero, max_eq_right (le_of_not_gt ha)]
    rfl

private theorem probability_transfer {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : ℕ → Set Ω)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ A n ↔ ω ∈ B n)
    (b : ℝ) (hb : Tendsto (fun n => P.real (B n)) atTop (𝓝 b)) :
    Tendsto (fun n => P.real (A n)) atTop (𝓝 b) := by
  classical
  let F := fun n ω => (A n).indicator (fun _ => (1 : ℝ)) ω -
    (B n).indicator (fun _ => (1 : ℝ)) ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [he] with ω hω
    apply tendsto_const_nhds.congr'
    exact hω.mono (fun n hn => by simp [F, Set.indicator, hn])
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => (2 : ℝ))
    (fun n => ((measurable_const.indicator (hA n)).sub
      (measurable_const.indicator (hB n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Filter.Eventually.of_forall (fun ω => by
      by_cases ha : ω ∈ A n <;> by_cases hb : ω ∈ B n <;> simp [Set.indicator, ha, hb])) hlim
  have hF (n : ℕ) : (∫ ω, F n ω ∂P) = P.real (A n) - P.real (B n) := by
    rw [integral_sub ((integrable_const 1).indicator (hA n))
      ((integrable_const 1).indicator (hB n)), integral_indicator_const 1 (hA n),
      integral_indicator_const 1 (hB n)]
    simp
  change Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) at hconv
  have h := hconv.add hb
  simpa only [hF, integral_zero, zero_add, sub_add_cancel] using h

private theorem center_origin_iff {p : ℕ} (t : Fin p → ℝ)
    (h_pair : ∀ a b, a ≠ b → t a + t b ≤ 0) :
    center p t = origin p ↔ ∀ a, t a ≤ 0 := by
  constructor
  · intro h a
    by_contra ha
    have hp : 0 < t a := lt_of_not_ge ha
    rw [center_of_pos t h_pair a hp] at h
    cases h
  · exact center_of_nonpos t

private theorem positive_weighted_second_moment (p : ℕ) (hp : 0 < p)
    (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (h_second : Integrable (fun x => radius x ^ 2) Q) (w ν : Fin p → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (hν : ∀ a, 0 < ν a)
    (hmass : ∀ a, Q (leg a) = ENNReal.ofReal (w a)) (a : Fin p) :
    0 < ∫ x, fold a x ^ 2 ∂Q := by
  obtain ⟨b, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun b => w b * ν b)
    ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  have hpos : 0 < w b * ν b := by
    by_contra hn
    have hall : ∀ c, w c = 0 := by
      intro c
      have hc : w c * ν c ≤ 0 := le_trans (hmax c (Finset.mem_univ _)) (le_of_not_gt hn)
      have hc' : w c ≤ 0 := by nlinarith [hν c]
      exact le_antisymm hc' (hw c)
    simp only [hall, Finset.sum_const_zero] at hsum
    norm_num at hsum
  have hwpos : 0 < w b := by nlinarith [hν b, hw b]
  have hmasspos : 0 < Q (leg b) := by rw [hmass b]; exact ENNReal.ofReal_pos.mpr hwpos
  apply (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => sq_nonneg (fold a x)))
    (by simpa only [fold_sq] using h_second)).mpr
  apply lt_of_lt_of_le hmasspos
  apply measure_mono
  rintro x ⟨r, rfl⟩
  rw [Function.mem_support, fold_sq]
  exact pow_ne_zero _ (ne_of_gt r.property)

/-- **Central limit theorem and stickiness of spider Fréchet means.** For a finite nonempty
spider, a probability law without origin mass and with finite second moment has unique
population and positive-size sample squared-distance minimizers. The coordinates under the
product law are i.i.d. `w` gives the leg probabilities and `ν` their positive conditional
radial means (its value on a zero-weight leg is immaterial).

A positive folded expectation gives eventual membership in that leg and a centered Gaussian
CLT, including the degenerate zero-variance Gaussian. A unique zero folded expectation, with
all other legs strictly negative, gives the positive-part Gaussian limit, its half-mass atom
at zero, and convergence of the exact-origin probabilities to one half. In particular, two
mass-carrying critical legs do not satisfy this unique-critical hypothesis. If all folded
expectations are negative, the sample mean is eventually exactly the origin and its scaled
distance vanishes. Every almost-sure threshold is allowed to depend on the sample path.

Sources: C. Shen, V. Patrangenaru and R. Moore, "A Phylogenetic Trees Analysis of SARS-CoV-2"
(2021), Section 3, Theorem 2 and Corollary 3, https://doi.org/10.48550/arXiv.2106.06918;
T. Hotz et al., "Sticky central limit theorems on open books", Ann. Appl. Probab. 23 (2013),
2238–2258, Proposition 5.6 and the partly sticky CLT, https://doi.org/10.1214/12-AAP899. -/
public theorem frechet_mean_clt_and_stickiness
    (p : ℕ) (hp : 0 < p) (Q : Measure (Spider p)) [IsProbabilityMeasure Q]
    (h_origin : Q {origin p} = 0)
    (h_second : Integrable (fun x => radius x ^ 2) Q)
    (w ν : Fin p → ℝ) (h_weights : ∀ a, 0 ≤ w a)
    (h_weights_sum : ∑ a, w a = 1) (h_means : ∀ a, 0 < ν a)
    (h_leg_mass : ∀ a, Q (leg a) = ENNReal.ofReal (w a))
    (h_leg_mean : ∀ a, ∫ x in leg a, radius x ∂Q = w a * ν a) :
    let P := Measure.infinitePi (fun _ : ℕ => Q)
    (∀ a, Measurable (fold a) ∧ Integrable (fold a) Q ∧
      Integrable (fun x => fold a x ^ 2) Q ∧
      (∫ x, fold a x ∂Q) = imbalance w ν a) ∧
    ∃ μ : Spider p, ∃ mean : ℕ → (ℕ → Spider p) → Spider p,
      IsUniqueMinimizer (populationObjective Q) μ ∧
      (∀ n, Measurable (mean n)) ∧
      (∀ n, 0 < n → ∀ ω, IsUniqueMinimizer (sampleObjective n ω) (mean n ω)) ∧
      (∀ a, 0 < imbalance w ν a →
        μ ∈ leg a ∧ radius μ = imbalance w ν a ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω ∈ leg a) ∧
        ∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω,
            f (Real.sqrt n * (fold a (mean n ω) - fold a μ)) ∂P)
            atTop (𝓝 (∫ z, f z ∂(gaussianReal 0 (variance (fold a) Q).toNNReal)))) ∧
      (∀ a, imbalance w ν a = 0 → (∀ b, b ≠ a → imbalance w ν b < 0) →
        μ = origin p ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n →
          mean n ω ∈ leg a ∨ mean n ω = origin p) ∧
        variance (fold a) Q = (∫ x, fold a x ^ 2 ∂Q) ∧
        0 < (∫ x, fold a x ^ 2 ∂Q) ∧
        (∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω, f (Real.sqrt n * fold a (mean n ω)) ∂P)
            atTop (𝓝 (∫ z, f (max z 0)
              ∂(gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal)))) ∧
        ((gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal).map (fun z => max z 0))
          {0} = (1 / 2 : ℝ≥0∞) ∧
        Tendsto (fun n : ℕ => (P {ω | mean n ω = origin p}).toReal)
          atTop (𝓝 (1 / 2 : ℝ))) ∧
      ((∀ a, imbalance w ν a < 0) →
        μ = origin p ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω = origin p) ∧
        (∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => Real.sqrt n * intrinsicDist (mean n ω) μ)
            atTop (𝓝 0)) ∧
        ∀ f : ℝ →ᵇ ℝ,
          Tendsto (fun n : ℕ => ∫ ω,
            f (Real.sqrt n * intrinsicDist (mean n ω) μ) ∂P) atTop (𝓝 (f 0)))
    := by
  refine ⟨?_, ?_⟩
  · intro a
    refine ⟨measurable_fold a, integrable_fold Q h_second a, ?_,
      integral_fold Q h_second w ν h_leg_mean a⟩
    simpa only [fold_sq] using h_second
  · let μ := center p (fun a => ∫ x, fold a x ∂Q)
    let mean := fun (n : ℕ) (ω : ℕ → Spider p) =>
      center p (fun a => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i))
    refine ⟨μ, mean, population_minimizer Q h_second, measurable_sample_center,
      fun n hn ω => sample_minimizer n hn ω, ?_, ?_, ?_⟩
    · intro a ha
      have hint := integral_fold Q h_second w ν h_leg_mean a
      have hpos : 0 < ∫ x, fold a x ∂Q := by rwa [hint]
      have hμ : μ = Sum.inr (a, ⟨∫ x, fold a x ∂Q, hpos⟩) :=
        center_of_pos _ (population_folds_add_nonpos Q h_second) a hpos
      refine ⟨?_, ?_, eventually_positive_center Q h_second a hpos, ?_⟩
      · rw [hμ]; exact ⟨_, rfl⟩
      · rw [hμ]; exact hint
      · let X := fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i) - ∫ x, fold a x ∂Q)
        let Y := fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n *
          (fold a (mean n ω) - fold a μ)
        have hX (n : ℕ) : Measurable (X n) :=
          ((measurable_average a n).sub_const _).const_mul _
        have hY (n : ℕ) : Measurable (Y n) := by
          simpa only [Y, mean, Function.comp_def] using
            (((measurable_fold a).comp (measurable_sample_center n)).sub_const (fold a μ)).const_mul
              (Real.sqrt n)
        have he : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
            ∀ᶠ n in atTop, X n ω = Y n ω := by
          filter_upwards [averages_tendsto Q h_second] with ω hω
          filter_upwards [(hω a).eventually (Ioi_mem_nhds hpos)] with n hn
          have hmean : fold a (mean n ω) = (n : ℝ)⁻¹ *
              ∑ i ∈ Finset.range n, fold a (ω i) := by
            apply fold_center_of_pos _ ?_ a hn
            exact average_folds_add_nonpos n ω
          have hpop : fold a μ = ∫ x, fold a x ∂Q := by rw [hμ]; simp [fold]
          simp only [X, Y, hmean, hpop]
        have hc := transfer_distribution (Measure.infinitePi fun _ : ℕ => Q)
          (gaussianReal 0 (variance (fold a) Q).toNNReal) id X Y hX hY (folded_clt Q h_second a) he
        exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
          hc.forall_aemeasurable measurable_id.aemeasurable).mp hc
    · intro a ha hb
      have ht : ∀ b, (∫ x, fold b x ∂Q) ≤ 0 := by
        intro b
        rw [integral_fold Q h_second w ν h_leg_mean b]
        by_cases he : b = a
        · subst b; exact le_of_eq ha
        · exact le_of_lt (hb b he)
      have hμ : μ = origin p := center_of_nonpos _ ht
      have he := eventually_critical_center Q h_second a (fun b hba => by
        simpa only [integral_fold Q h_second w ν h_leg_mean b] using hb b hba)
      have hv : variance (fold a) Q = ∫ x, fold a x ^ 2 ∂Q := by
        rw [variance_eq_integral (measurable_fold a).aemeasurable,
          integral_fold Q h_second w ν h_leg_mean a, ha]
        simp
      refine ⟨hμ, he, hv, positive_second_moment Q h_origin h_second a, ?_, ?_, ?_⟩
      · let X := fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i))
        let W := fun (n : ℕ) (ω : ℕ → Spider p) => max (X n ω) 0
        let Y := fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n * fold a (mean n ω)
        let G := gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal
        have hc : TendstoInDistribution X atTop id
            (fun _ => Measure.infinitePi fun _ : ℕ => Q) G := by
          simpa only [X, G, integral_fold Q h_second w ν h_leg_mean a, ha, sub_zero, hv]
            using folded_clt Q h_second a
        have hW (n : ℕ) : Measurable (W n) :=
          ((measurable_average a n).const_mul (Real.sqrt n)).max measurable_const
        have hY (n : ℕ) : Measurable (Y n) := by
          simpa only [Y, mean, Function.comp_def] using
            ((measurable_fold a).comp (measurable_sample_center n)).const_mul (Real.sqrt n)
        have heq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
            ∀ᶠ n in atTop, W n ω = Y n ω := by
          filter_upwards [averages_tendsto Q h_second] with ω hω
          have hneg : ∀ b, ∀ᶠ n : ℕ in atTop, b ≠ a →
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i) < 0 := by
            intro b
            by_cases hba : b = a
            · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hba))
            · have hb' : (∫ x, fold b x ∂Q) < 0 := by
                simpa only [integral_fold Q h_second w ν h_leg_mean b] using hb b hba
              exact ((hω b).eventually (Iio_mem_nhds hb')).mono (fun n hn _ => hn)
          filter_upwards [Filter.eventually_all.mpr hneg] with n hn
          have hmean : fold a (mean n ω) =
              max ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) 0 := by
            apply fold_center_of_others_nonpos _ ?_ a (fun b hba => le_of_lt (hn b hba))
            exact average_folds_add_nonpos n ω
          dsimp only [W, X, Y]
          rw [hmean, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
        have hc' := transfer_distribution (Measure.infinitePi fun _ : ℕ => Q) G
          (fun z => max z 0) W Y hW hY
          (hc.continuous_comp (g := fun z => max z 0) (continuous_id.max continuous_const)) heq
        exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
          hc'.forall_aemeasurable hc'.aemeasurable_limit).mp hc'
      · apply gaussian_positive_part_atom
        exact ne_of_gt (Real.toNNReal_pos.mpr
          (positive_weighted_second_moment p hp Q h_second w ν h_weights h_weights_sum
            h_means h_leg_mass a))
      · let P := Measure.infinitePi fun _ : ℕ => Q
        let X := fun (n : ℕ) (ω : ℕ → Spider p) => Real.sqrt n *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i))
        let G := gaussianReal 0 (∫ x, fold a x ^ 2 ∂Q).toNNReal
        have hX (n : ℕ) : Measurable (X n) := (measurable_average a n).const_mul _
        have hGpos : (∫ x, fold a x ^ 2 ∂Q).toNNReal ≠ 0 :=
          ne_of_gt (Real.toNNReal_pos.mpr (positive_second_moment Q h_origin h_second a))
        let : NullSingletonClass G := nullSingletonClass_gaussianReal hGpos
        have hc : TendstoInDistribution X atTop id (fun _ => P) G := by
          simpa only [X, P, G, integral_fold Q h_second w ν h_leg_mean a, ha, sub_zero, hv]
            using folded_clt Q h_second a
        have hf : (G.map id) (frontier (Set.Iic 0)) = 0 := by
          rw [Measure.map_id, frontier_Iic]
          exact measure_singleton 0
        have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hc.tendsto hf
        change Tendsto (fun n => (P.map (X n)) (Set.Iic 0)) atTop
          (𝓝 ((G.map id) (Set.Iic 0))) at hport
        rw [Measure.map_id] at hport
        have hhalf : G (Set.Iic 0) = (1 / 2 : ℝ≥0∞) :=
          gaussianReal_Iic_zero _ hGpos
        have hbprob : Tendsto (fun n => P.real {ω | X n ω ≤ 0}) atTop (𝓝 (1 / 2 : ℝ)) := by
          have h := (ENNReal.continuousAt_toReal (measure_ne_top G (Set.Iic 0))).tendsto.comp hport
          have hmap (n : ℕ) : (P.map (X n)) (Set.Iic 0) = P {ω | X n ω ≤ 0} := by
            rw [Measure.map_apply (hX n) measurableSet_Iic]
            rfl
          simpa only [Function.comp_def, hmap, hhalf, Measure.real, ENNReal.toReal_div,
            ENNReal.toReal_one, ENNReal.toReal_ofNat] using h
        apply probability_transfer P (fun n => {ω | mean n ω = origin p})
          (fun n => {ω | X n ω ≤ 0}) ?_ ?_ ?_ (1 / 2) hbprob
        · intro n
          exact (measurable_origin p).preimage (measurable_sample_center n)
        · exact fun n => measurableSet_le (hX n) measurable_const
        · filter_upwards [averages_tendsto Q h_second] with ω hω
          have hneg : ∀ b, ∀ᶠ n : ℕ in atTop, b ≠ a →
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i) < 0 := by
            intro b
            by_cases hba : b = a
            · exact Filter.Eventually.of_forall (fun _ h => False.elim (h hba))
            · have hb' : (∫ x, fold b x ∂Q) < 0 := by
                simpa only [integral_fold Q h_second w ν h_leg_mean b] using hb b hba
              exact ((hω b).eventually (Iio_mem_nhds hb')).mono (fun n hn _ => hn)
          filter_upwards [Filter.eventually_all.mpr hneg, eventually_ge_atTop (1 : ℕ)]
            with n hn hsize
          change center p (fun b => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold b (ω i)) =
            origin p ↔ X n ω ≤ 0
          rw [center_origin_iff _ ?_]
          · have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr
              (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hsize)
            constructor
            · intro h
              exact mul_nonpos_of_nonneg_of_nonpos hsn.le (h a)
            · intro h b
              by_cases hba : b = a
              · subst b
                change Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fold a (ω i)) ≤ 0 at h
                nlinarith
              · exact le_of_lt (hn b hba)
          · exact average_folds_add_nonpos n ω
    · intro ha
      have ht : ∀ a, (∫ x, fold a x ∂Q) < 0 := by
        intro a
        simpa only [integral_fold Q h_second w ν h_leg_mean a] using ha a
      have hμ : μ = origin p := center_of_nonpos _ (fun a => le_of_lt (ht a))
      have hs : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
          ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → mean n ω = origin p :=
        eventually_sticky_center Q h_second ht
      have hlim : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => Q),
          Tendsto (fun n : ℕ => Real.sqrt n * intrinsicDist (mean n ω) μ) atTop (𝓝 0) := by
        filter_upwards [hs] with ω hω
        obtain ⟨N, hN, hmean⟩ := hω
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        simp [hmean n hn, hμ, origin, intrinsicDist, radius]
      refine ⟨hμ, hs, hlim, ?_⟩
      intro f
      have hfmeas (n : ℕ) : Measurable (fun ω =>
          f (Real.sqrt n * intrinsicDist (mean n ω) μ)) := by
        rw [hμ]
        simpa only [distance_origin, mean, Function.comp_def] using f.continuous.measurable.comp
          (((measurable_radius p).comp (measurable_sample_center n)).const_mul (Real.sqrt n))
      have hconv := tendsto_integral_of_dominated_convergence
        (fun _ : ℕ → Spider p => ‖f‖) (fun n => (hfmeas n).aestronglyMeasurable)
        (integrable_const _) (fun n => Filter.Eventually.of_forall (fun ω =>
          f.norm_coe_le_norm _))
        (hlim.mono (fun ω hω => (f.continuous.tendsto 0).comp hω))
      simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        using hconv

end WantedExt.Biology.SpiderFrechetMeanWanted
