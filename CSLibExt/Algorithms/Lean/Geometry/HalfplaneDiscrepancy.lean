/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.EpsilonNets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Halfplane discrepancy

How far can the fraction of a finite sample on one side of a line differ from the area
on that side of the unit square? The supremum of this absolute difference is unchanged
if one allows open as well as closed halfplanes: an open side is the complement of the
*oppositely oriented* closed side. The two sides with the same orientation need not have
the same empirical mass.

## Reference

* David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020,
  [Lecture 15](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf),
  “Halfplane Discrepancy”, pp. 94–95 (definitions and boundary remark).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry

open MeasureTheory Set

/-- An oriented affine halfplane in the real plane, in normal form `a*x + b*y ≤ t`.
The normal is nonzero but need not have length one. In particular `b = 0` is allowed. -/
structure AffineHalfplane where
  /-- Coefficients of the two coordinates. -/
  normal : ℝ × ℝ
  /-- Level of the bounding line. -/
  offset : ℝ
  /-- The affine inequality cuts the plane into two proper sides. -/
  normal_ne_zero : normal ≠ 0

namespace AffineHalfplane

/-- The closed side includes every point on the bounding line. -/
def closedSide (h : AffineHalfplane) : Set (ℝ × ℝ) :=
  {p | h.normal.1 * p.1 + h.normal.2 * p.2 ≤ h.offset}

/-- The open side omits every point on the bounding line. -/
def openSide (h : AffineHalfplane) : Set (ℝ × ℝ) :=
  {p | h.normal.1 * p.1 + h.normal.2 * p.2 < h.offset}

/-- Reverse the orientation while keeping the same bounding line. -/
noncomputable def opposite (h : AffineHalfplane) : AffineHalfplane :=
  ⟨-h.normal, -h.offset, neg_ne_zero.mpr h.normal_ne_zero⟩

/-- The complement of an open side is closed and oppositely oriented. -/
theorem closedSide_opposite (h : AffineHalfplane) : h.opposite.closedSide = h.openSideᶜ := by
  ext p
  change -h.normal.1 * p.1 + -h.normal.2 * p.2 ≤ -h.offset ↔
    ¬ h.normal.1 * p.1 + h.normal.2 * p.2 < h.offset
  rw [neg_mul, neg_mul, ← neg_add, neg_le_neg_iff, not_lt]

/-- The oriented vertical cut `x ≤ t`. -/
noncomputable def vertical (t : ℝ) : AffineHalfplane :=
  ⟨(1, 0), t, fun h => one_ne_zero (congrArg Prod.fst h)⟩

/-- Reversing a closed cut and omitting the boundary gives its exact complement. -/
theorem openSide_opposite (h : AffineHalfplane) : h.opposite.openSide = h.closedSideᶜ := by
  ext p
  change -h.normal.1 * p.1 + -h.normal.2 * p.2 < -h.offset ↔
    ¬ h.normal.1 * p.1 + h.normal.2 * p.2 ≤ h.offset
  rw [neg_mul, neg_mul, ← neg_add, neg_lt_neg_iff, not_le]

/-- The strict affine inequality defines a measurable set. -/
theorem measurableSet_openSide (h : AffineHalfplane) : MeasurableSet h.openSide :=
  measurableSet_lt ((measurable_const.mul measurable_fst).add
    (measurable_const.mul measurable_snd)) measurable_const

/-- The weak affine inequality defines a measurable set. -/
theorem measurableSet_closedSide (h : AffineHalfplane) : MeasurableSet h.closedSide :=
  measurableSet_le ((measurable_const.mul measurable_fst).add
    (measurable_const.mul measurable_snd)) measurable_const

end AffineHalfplane

/-- The closed unit square, with its edges and corners. -/
def unitSquare : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Planar Lebesgue measure restricted to the unit square. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) := volume.restrict unitSquare

instance : IsProbabilityMeasure unitSquareMeasure where
  measure_univ := by
    rw [unitSquareMeasure, Measure.restrict_apply_univ]
    change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod, Real.volume_Icc]
    norm_num

/-- Discrepancy of a range: its area in the square minus its finite sample fraction,
in absolute value. -/
noncomputable def rangeDiscrepancy (P : Finset (ℝ × ℝ)) (s : Set (ℝ × ℝ)) : ℝ :=
  |unitSquareMeasure.real s - Hypergraph.rangeMass P s|

private theorem rangeMass_mem_unitInterval (P : Finset (ℝ × ℝ)) (hP : P.Nonempty)
    (s : Set (ℝ × ℝ)) : Hypergraph.rangeMass P s ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [Hypergraph.rangeMass_eq_card_filter]
  have hpos : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  refine ⟨by positivity, (div_le_iff₀ hpos).2 ?_⟩
  simpa using (Nat.cast_le (α := ℝ)).2 (P.card_filter_le (· ∈ s))

/-- For a nonempty sample `P`, both masses are between zero and one, hence so is their absolute
difference. -/
theorem rangeDiscrepancy_mem_Icc (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) (s : Set (ℝ × ℝ)) :
    rangeDiscrepancy P s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hm₀, hm₁⟩ := rangeMass_mem_unitInterval P hP s
  have ha₀ : 0 ≤ unitSquareMeasure.real s := measureReal_nonneg
  have ha₁ : unitSquareMeasure.real s ≤ 1 := measureReal_le_one
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem rangeMass_compl (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) (s : Set (ℝ × ℝ)) :
    Hypergraph.rangeMass P sᶜ = 1 - Hypergraph.rangeMass P s := by
  classical
  simp only [Hypergraph.rangeMass_eq_card_filter, mem_compl_iff]
  have hpos : (P.card : ℝ) ≠ 0 := by exact_mod_cast hP.card_ne_zero
  have hsum := Finset.card_filter_add_card_filter_not (s := P) (· ∈ s)
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hpos, one_mul, add_comm, ← Nat.cast_add, hsum]

/-- For a nonempty finite sample `P` and a measurable set `s`, the complement `sᶜ` has the same
discrepancy as `s`. -/
theorem rangeDiscrepancy_compl (P : Finset (ℝ × ℝ)) (hP : P.Nonempty) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) : rangeDiscrepancy P sᶜ = rangeDiscrepancy P s := by
  -- The area and the sample fraction of `sᶜ` are one minus those of `s`, so their signed
  -- difference changes sign and its absolute value is unchanged.
  simp only [rangeDiscrepancy, measureReal_compl hs, probReal_univ, rangeMass_compl P hP]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- **Halfplane discrepancy.** For a finite nonempty sample `P` in the unit square, this is the
supremum over all proper closed affine halfplanes of the absolute difference between the area
cut from the square and the fraction of `P` in the halfplane, including its boundary. Allowing
open halfplanes too gives the same supremum; see `halfplaneDiscrepancy_spec`. -/
noncomputable def halfplaneDiscrepancy (P : Finset (ℝ × ℝ)) : ℝ :=
  sSup (range fun h : AffineHalfplane => rangeDiscrepancy P h.closedSide)

/-- The unit-square sampling specification for a real discrepancy value `d`: normalization,
the area and counting formula, the complementary sides, and both least-upper-bound laws. -/
structure HalfplaneDiscrepancySpec (P : Finset (ℝ × ℝ)) (d : ℝ) : Prop where
  /-- The reference area and the sample each have total mass one on the square. -/
  normalized : unitSquareMeasure.real unitSquare = 1 ∧ Hypergraph.rangeMass P unitSquare = 1
  /-- The closed inequality retains points on the line in the numerator. -/
  closed_error : ∀ h : AffineHalfplane, rangeDiscrepancy P h.closedSide =
    |volume.real (h.closedSide ∩ unitSquare) - ((h.closedSide ∩ (P : Set (ℝ × ℝ))).ncard : ℝ) /
      P.card|
  /-- The open side has the error of the closed side facing the other way. -/
  open_error : ∀ h : AffineHalfplane,
    rangeDiscrepancy P h.openSide = rangeDiscrepancy P h.opposite.closedSide
  /-- `d` is the least upper bound over all proper closed halfplanes. -/
  closed_lub : IsLUB (range fun h : AffineHalfplane => rangeDiscrepancy P h.closedSide) d
  /-- Allowing either boundary convention gives the same least upper bound. -/
  mixed_lub : IsLUB ((range fun h : AffineHalfplane => rangeDiscrepancy P h.closedSide) ∪
    (range fun h : AffineHalfplane => rangeDiscrepancy P h.openSide)) d
  /-- Absolute sampling error never exceeds one. -/
  bounds : d ∈ Icc (0 : ℝ) 1

/-- **Halfplane discrepancy with either boundary convention.** For a nonempty finite sample in
the closed unit square, take the absolute difference between the Lebesgue area cut from the
square and the fraction of the sample on the closed side. Its supremum over all proper affine
halfplanes is also the supremum when one may include or omit the boundary: each open side is the
complement of an opposite closed side (`AffineHalfplane.closedSide_opposite`), and complementing
a measurable set keeps its discrepancy (`rangeDiscrepancy_compl`). -/
theorem halfplaneDiscrepancy_spec (P : Finset (ℝ × ℝ)) (hP : P.Nonempty)
    (hU : (P : Set (ℝ × ℝ)) ⊆ unitSquare) :
    HalfplaneDiscrepancySpec P (halfplaneDiscrepancy P) := by
  let closed := fun h : AffineHalfplane => rangeDiscrepancy P h.closedSide
  have hne : (range closed).Nonempty := ⟨_, mem_range_self (AffineHalfplane.vertical 0)⟩
  have hbound : 1 ∈ upperBounds (range closed) := by
    rintro _ ⟨h, rfl⟩
    exact (rangeDiscrepancy_mem_Icc P hP h.closedSide).2
  have hlub := isLUB_csSup hne ⟨1, hbound⟩
  have hopen (h : AffineHalfplane) : rangeDiscrepancy P h.openSide = closed h.opposite := by
    simpa only [closed, AffineHalfplane.closedSide_opposite] using
      (rangeDiscrepancy_compl P hP h.measurableSet_openSide).symm
  refine ⟨⟨?_, ?_⟩, ?_, hopen, hlub, ?_, ?_⟩
  · rw [unitSquareMeasure, measureReal_restrict_apply_self, ← measureReal_restrict_apply_univ]
    exact probReal_univ (μ := unitSquareMeasure)
  · classical
    rw [Hypergraph.rangeMass_eq_card_filter, Finset.filter_eq_self.mpr (fun x hx => hU hx)]
    exact div_self (by exact_mod_cast hP.card_ne_zero)
  · intro h
    rw [rangeDiscrepancy, unitSquareMeasure, measureReal_restrict_apply h.measurableSet_closedSide,
      Hypergraph.rangeMass]
  · rw [union_eq_left.mpr]
    · exact hlub
    · rintro _ ⟨h, rfl⟩
      exact ⟨h.opposite, (hopen h).symm⟩
  · obtain ⟨y, h, rfl⟩ := hne
    exact ⟨(rangeDiscrepancy_mem_Icc P hP h.closedSide).1.trans
      (hlub.1 (mem_range_self h)), hlub.2 hbound⟩

end Cslib.Algorithms.Lean.Geometry
