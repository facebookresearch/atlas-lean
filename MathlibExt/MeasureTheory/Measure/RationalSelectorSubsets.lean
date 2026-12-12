/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Nonmeasurable subsets inside sets of positive Lebesgue outer measure

A partial selector for translation by rational numbers has at most one point in each rational
coset. Its measurable subsets have measure zero by Steinhaus's theorem. Selecting one point in
each coset met by an arbitrary set gives a partial selector inside that set; countably many
rational shifts of the selector cover the original set.
-/

public section

open Set MeasureTheory Filter
open scoped Pointwise Topology ENNReal

namespace MeasureTheory

/-- **Every Lebesgue measurable subset of a rational-coset selector is null.**
Suppose that two points of $V\subseteq\mathbb R$ whose difference is rational must be equal.
Then every Lebesgue measurable subset of $V$ has measure zero. The set $V$ itself need not be
measurable or bounded, nor must it meet every coset.

Source: posed for the selector in §4.4 as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §4.6, Exercise 4.13, p. 40, https://bass.math.uconn.edu/.
The hint on p. 419 uses disjoint rational translates inside a bounded interval. The proof here
instead applies Steinhaus’s theorem (also posed as Exercise 4.11, p. 40) to a Borel subset of
equal measure. This argument works for any partial selector. -/
theorem volume_eq_zero_of_subset_rational_selector {V B : Set ℝ}
    (hV : ∀ x ∈ V, ∀ y ∈ V, ∀ q : ℚ, x - y = q → x = y)
    (hB : B ⊆ V) (hm : NullMeasurableSet B volume) : volume B = 0 := by
  by_contra hpos
  obtain ⟨K, hKB, hKm, hKeq⟩ := hm.exists_measurable_subset_ae_eq
  have hk : 0 < volume K := (measure_congr hKeq).symm ▸ pos_iff_ne_zero.mpr hpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume K hKm hk)
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
  have hqK : (q : ℝ) ∈ K - K := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]; exact hqε)
  obtain ⟨x, hx, y, hy, he⟩ := Set.mem_sub.mp hqK
  have hxy := hV x (hB (hKB hx)) y (hB (hKB hy)) q he
  exact hq.ne' (by simpa [hxy] using he.symm)

/-- **Every set of positive Lebesgue outer measure contains a nonmeasurable partial selector.**
A subset $A$ of the real line has positive Lebesgue outer measure if and only if it contains a
set $V$ which is not Lebesgue measurable and which meets each rational coset represented in $A$
exactly once. The covering by rational translates expresses existence of a representative; the
difference condition gives uniqueness. No measurability hypothesis on $A$ is needed.

Source: the question for measurable $A$ is posed as an exercise in Richard F. Bass, *Real
Analysis for Graduate Students*, version 5.0, §4.6, Exercise 4.14, p. 40,
https://bass.math.uconn.edu/. The hint on pp. 419–420 rescales to the unit interval and
intersects $A$ with shifts of the fixed selector from §4.4. We retain its contradiction by a
countable union of null translates, using rational shifts of both signs. Choosing the
representatives in $A$ gives the stronger conclusion and does not need $A$ to be measurable. -/
theorem volume_pos_iff_exists_nonmeasurable_rational_selector (A : Set ℝ) :
    0 < volume A ↔ ∃ V ⊆ A, ¬ NullMeasurableSet V volume ∧
      (∀ x ∈ V, ∀ y ∈ V, ∀ q : ℚ, x - y = q → x = y) ∧
      A ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) ⁻¹' V := by
  constructor
  · intro hA
    let H := (Rat.castHom ℝ).toAddMonoidHom.range
    let π : ℝ → ℝ ⧸ H := QuotientAddGroup.mk
    obtain ⟨V, hVA, hbij⟩ := A.exists_subset_bijOn π
    have hv : ∀ x ∈ V, ∀ y ∈ V, ∀ q : ℚ, x - y = q → x = y := by
      intro x hx y hy q he
      apply hbij.injOn hx hy
      exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨q, he.symm⟩
    have hcover : A ⊆ ⋃ q : ℚ, (fun x : ℝ ↦ x + (q : ℝ)) ⁻¹' V := by
      intro x hx
      obtain ⟨v, hv, he⟩ := hbij.surjOn (mem_image_of_mem π hx)
      obtain ⟨q, hq⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp he : v - x ∈ H)
      refine mem_iUnion.mpr ⟨q, ?_⟩
      change x + (q : ℝ) ∈ V
      change (q : ℝ) = v - x at hq
      simpa only [hq, add_sub_cancel] using hv
    refine ⟨V, hVA, ?_, hv, hcover⟩
    intro hm
    have hz := volume_eq_zero_of_subset_rational_selector hv Subset.rfl hm
    apply hA.ne'
    exact measure_mono_null hcover (measure_iUnion_null fun q ↦ by
      rw [measure_preimage_add_right, hz])
  · rintro ⟨V, hVA, hn, _⟩
    exact pos_iff_ne_zero.mpr fun hz ↦ hn (.of_null (measure_mono_null hVA hz))

end MeasureTheory
