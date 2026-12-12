/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import MathlibExt.Probability.BrayCurtis
public import MathlibExt.Probability.TotalVariationDistance

import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Bray–Curtis dissimilarity as a total variation distance

For nonnegative abundance vectors `x` and `y` on the same finite type, whose singletons are
measurable, with the same positive total `c`, the Bray–Curtis dissimilarity `brayCurtis x y`
equals the total variation distance between the relative-abundance measures
`relativeAbundance x c` and `relativeAbundance y c`. The proof rewrites the dissimilarity to
half the `L¹` distance of the normalized masses with `brayCurtis_eq_tvDist_of_sum_eq`, then
identifies the set-supremum distance with the same half-`L¹` sum: each measurable set contributes
the absolute partial sum over its elements, the positive part attains the supremum, and the two
halves agree because the coordinate differences sum to zero.

## References

* J. R. Bray and J. T. Curtis, "An ordination of the upland forest communities of southern
  Wisconsin", Ecological Monographs 27 (1957), 325–349, https://doi.org/10.2307/1942268.
* Human Microbiome Project Consortium, "Structure, function and diversity of the healthy human
  microbiome", Nature 486 (2012), 207–214, Figures 1B and 3D, https://doi.org/10.1038/nature11234.
-/

@[expose] public section

namespace WantedExt.Biology.BrayCurtisWanted

open MeasureTheory

/-- For a vector `x : ι → ℝ` on a finite type and a real `c`, the finite measure that gives each
type `i` the mass `max (x i / c) 0`. For nonnegative `x` whose total `∑ i, x i` equals a positive
`c`, these masses are the relative abundances `x i / c`; this declaration does not state that the
measure is then a probability measure. -/
noncomputable def relativeAbundance {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (x : ι → ℝ) (c : ℝ) : FiniteMeasure ι :=
  ⟨Measure.sum (fun i => (x i / c).toNNReal • Measure.dirac i), by infer_instance⟩

open scoped Classical in
/-- Real mass of a set under a relative-abundance measure: for nonnegative `x` and positive
`c` on a finite type with measurable singletons, the real total mass of `s` is the sum of the
normalized abundances over the elements of `s`. -/
private theorem toReal_relativeAbundance_apply {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (x : ι → ℝ) (c : ℝ) (hx : ∀ i, 0 ≤ x i) (hc : 0 < c)
    (s : Set ι) :
    ((relativeAbundance x c : Measure ι) s).toReal
      = ∑ i ∈ Finset.univ.filter (· ∈ s), x i / c := by
  have hnn : ∀ i, 0 ≤ x i / c := fun i => div_nonneg (hx i) hc.le
  have hval : ((relativeAbundance x c : Measure ι) s)
      = ∑ i ∈ Finset.univ.filter (· ∈ s), (↑((x i / c).toNNReal) : ENNReal) := by
    change Measure.sum (fun i => (x i / c).toNNReal • Measure.dirac i) s =
      ∑ i ∈ Finset.univ.filter (· ∈ s), (↑((x i / c).toNNReal) : ENNReal)
    rw [Measure.sum_apply_of_countable]
    simp only [Measure.coe_nnreal_smul_apply, Measure.dirac_apply]
    rw [tsum_fintype]
    have h3 : ∀ i : ι, (↑((x i / c).toNNReal) : ENNReal) * s.indicator 1 i
        = (if i ∈ s then (↑((x i / c).toNNReal) : ENNReal) else 0) := by
      intro i
      split_ifs with hi
      · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
      · rw [Set.indicator_of_notMem hi, mul_zero]
    simp only [h3, ← Finset.sum_filter]
  have hne : ∀ i ∈ Finset.univ.filter (· ∈ s),
      (↑((x i / c).toNNReal) : ENNReal) ≠ ⊤ :=
    fun i _ => ENNReal.coe_ne_top
  rw [hval, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.coe_nnreal_eq, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  exact Real.coe_toNNReal _ (hnn i)

open scoped Classical in
/-- The negative part sums to the negation of the nonnegative part when the total is zero. -/
private theorem sum_filter_not_nonneg_eq_neg {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hsum : ∑ i, d i = 0) :
    ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), d i
      = -∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i := by
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i)
      + (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), d i)
      = ∑ i, d i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ d i) d
  rw [hsum] at h2
  exact eq_neg_of_add_eq_zero_right h2

open scoped Classical in
/-- Half the `L¹` norm is the sum over the nonnegative part when the total is zero. -/
private theorem half_sum_abs_eq_sum_filter_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hsum : ∑ i, d i = 0) :
    (1 / 2) * ∑ i, |d i|
      = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i := by
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), |d i|)
      + (∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), |d i|)
      = ∑ i, |d i| :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ d i) (fun i => |d i|)
  have hP : ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), |d i|
      = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact abs_of_nonneg hi
  have hQ : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), |d i|
      = -∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), d i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact abs_of_neg (not_le.mp hi)
  have hQ' := sum_filter_not_nonneg_eq_neg d hsum
  rw [hP, hQ, hQ'] at h1
  linarith

open scoped Classical in
/-- Every partial sum is bounded in absolute value by the nonnegative part when the total
is zero. -/
private theorem abs_sum_le_sum_filter_nonneg {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (hsum : ∑ i, d i = 0) (F : Finset ι) :
    |∑ i ∈ F, d i| ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i := by
  have hsplit : (∑ i ∈ F.filter (fun i => 0 ≤ d i), d i)
      + (∑ i ∈ F.filter (fun i => ¬ 0 ≤ d i), d i)
      = ∑ i ∈ F, d i :=
    Finset.sum_filter_add_sum_filter_not F (fun i => 0 ≤ d i) d
  have hA_nonneg : 0 ≤ ∑ i ∈ F.filter (fun i => 0 ≤ d i), d i :=
    Finset.sum_nonneg fun i hi => (Finset.mem_filter.mp hi).2
  have hB_nonpos : ∑ i ∈ F.filter (fun i => ¬ 0 ≤ d i), d i ≤ 0 :=
    Finset.sum_nonpos fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2
  have hAsub : F.filter (fun i => 0 ≤ d i)
      ⊆ Finset.univ.filter (fun i => 0 ≤ d i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, hi.2⟩
  have hAle : ∑ i ∈ F.filter (fun i => 0 ≤ d i), d i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ d i), d i :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub fun i hi _ => by
      simp only [Finset.mem_filter] at hi
      exact hi.2
  have hBsub : F.filter (fun i => ¬ 0 ≤ d i)
      ⊆ Finset.univ.filter (fun i => ¬ 0 ≤ d i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, hi.2⟩
  have hBle : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ d i), d i
      ≤ ∑ i ∈ F.filter (fun i => ¬ 0 ≤ d i), d i :=
    Finset.sum_le_sum_of_subset_of_nonpos hBsub fun i hi _ => by
      simp only [Finset.mem_filter] at hi
      exact le_of_not_ge hi.2
  have hQ' := sum_filter_not_nonneg_eq_neg d hsum
  rw [abs_le]
  constructor
  · linarith
  · linarith

open scoped Classical in
/-- The set-supremum distance between relative-abundance measures is half the `L¹` distance of
the normalized masses, for nonnegative `x` and `y` on a finite type with measurable singletons
and the same positive total `c`. -/
private theorem totalVariationDist_relativeAbundance {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (c : ℝ) (hc : 0 < c) (hxc : (∑ i, x i) = c) (hyc : (∑ i, y i) = c) :
    MathlibExt.Probability.TotalVariationDistance.totalVariationDist
        (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι)
      = (1 / 2) * ∑ i, |x i / c - y i / c| := by
  have hdiff : ∀ s : Set ι, ((relativeAbundance x c : Measure ι) s).toReal
      - ((relativeAbundance y c : Measure ι) s).toReal
      = ∑ i ∈ Finset.univ.filter (· ∈ s), (x i / c - y i / c) := by
    intro s
    rw [toReal_relativeAbundance_apply x c hx hc s,
      toReal_relativeAbundance_apply y c hy hc s, ← Finset.sum_sub_distrib]
  have hsumx : ∑ i, x i / c = 1 := by
    rw [← Finset.sum_div, hxc, div_self hc.ne']
  have hsumy : ∑ i, y i / c = 1 := by
    rw [← Finset.sum_div, hyc, div_self hc.ne']
  have hsum0 : ∑ i, (x i / c - y i / c) = 0 := by
    rw [Finset.sum_sub_distrib, hsumx, hsumy, sub_self]
  have hub : ∀ s : { s : Set ι // MeasurableSet s },
      |((relativeAbundance x c : Measure ι) s.1).toReal
        - ((relativeAbundance y c : Measure ι) s.1).toReal|
        ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c), (x i / c - y i / c) := by
    intro s
    rw [hdiff]
    exact abs_sum_le_sum_filter_nonneg (fun i => x i / c - y i / c) hsum0 _
  have hPmeas : MeasurableSet
      (↑(Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c)) : Set ι) :=
    Finset.measurableSet _
  -- The instance below is explicit so that it matches the one `hdiff` produces.
  have hPfilter : @Finset.filter ι
        (· ∈ (↑(Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c)) : Set ι))
        (fun a => Classical.propDecidable
          (a ∈ (↑(Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c)) : Set ι)))
        Finset.univ
      = Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
  have hbdd : BddAbove (Set.range fun s : { s : Set ι // MeasurableSet s } =>
      |((relativeAbundance x c : Measure ι) s.1).toReal
        - ((relativeAbundance y c : Measure ι) s.1).toReal|) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c), (x i / c - y i / c), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hub s
  have hle : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
      (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c), (x i / c - y i / c) :=
    ciSup_le fun s => hub s
  have hge : ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c), (x i / c - y i / c)
      ≤ MathlibExt.Probability.TotalVariationDistance.totalVariationDist
        (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι) := by
    have hmem : |((relativeAbundance x c : Measure ι)
          (↑(Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c)) : Set ι)).toReal
          - ((relativeAbundance y c : Measure ι)
            (↑(Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c)) : Set ι)).toReal|
        ≤ MathlibExt.Probability.TotalVariationDistance.totalVariationDist
          (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι) :=
      le_ciSup hbdd ⟨_, hPmeas⟩
    rw [hdiff, hPfilter] at hmem
    have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c),
        (x i / c - y i / c) :=
      Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi
    rw [abs_of_nonneg hnonneg] at hmem
    exact hmem
  have heq : MathlibExt.Probability.TotalVariationDistance.totalVariationDist
      (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι)
      = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ x i / c - y i / c), (x i / c - y i / c) :=
    le_antisymm hle hge
  rw [heq]
  exact (half_sum_abs_eq_sum_filter_nonneg (fun i => x i / c - y i / c) hsum0).symm

/-- **Bray–Curtis dissimilarity as a total variation distance.** Let `x` and `y` be nonnegative
abundance vectors on the same finite type, whose singletons are measurable, with the same
positive total `c = ∑ i, x i = ∑ i, y i`. Then the Bray–Curtis dissimilarity of `x` and `y`
equals the total variation distance between the relative-abundance measures of `x` and `y`
at scale `c`.

Sources: J. R. Bray and J. T. Curtis, "An ordination of the upland forest communities of
southern Wisconsin", Ecological Monographs 27 (1957), 325–349,
https://doi.org/10.2307/1942268; Human Microbiome Project Consortium, "Structure, function and
diversity of the healthy human microbiome", Nature 486 (2012), 207–214, Figures 1B and 3D,
https://doi.org/10.1038/nature11234. -/
public theorem brayCurtis_eq_totalVariationDist_relativeAbundance {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (c : ℝ) (hc : 0 < c)
    (hxc : (∑ i, x i) = c) (hyc : (∑ i, y i) = c) :
    MathlibExt.Probability.brayCurtis x y =
      MathlibExt.Probability.TotalVariationDistance.totalVariationDist
        (relativeAbundance x c : Measure ι) (relativeAbundance y c : Measure ι) := by
  rw [MathlibExt.Probability.brayCurtis_eq_tvDist_of_sum_eq x y hc hxc hyc,
    MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
    totalVariationDist_relativeAbundance x y hx hy c hc hxc hyc]
  change (∑ i, |x i / c - y i / c|) / 2 = (1 / 2) * ∑ i, |x i / c - y i / c|
  ring

end WantedExt.Biology.BrayCurtisWanted
