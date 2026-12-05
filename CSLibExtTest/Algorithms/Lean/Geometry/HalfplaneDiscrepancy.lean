/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.HalfplaneDiscrepancy

/-! # Tests for halfplane discrepancy -/

open MeasureTheory Set Hypergraph Cslib.Algorithms.Lean.Geometry

namespace HalfplaneDiscrepancyTest

-- An ordinary client obtains both the mixed supremum and its bounds from one specification.
example (P : Finset (ℝ × ℝ)) (hne : P.Nonempty) (hin : (P : Set (ℝ × ℝ)) ⊆ unitSquare) :
    sSup ((range fun h : AffineHalfplane => rangeDiscrepancy P h.closedSide) ∪
      (range fun h : AffineHalfplane => rangeDiscrepancy P h.openSide)) ∈ Icc (0 : ℝ) 1 := by
  have spec := halfplaneDiscrepancy_spec P hne hin
  have lub := spec.mixed_lub
  rw [lub.csSup_eq ⟨_, Or.inl (mem_range_self (AffineHalfplane.vertical 0))⟩]
  exact spec.bounds

private noncomputable abbrev cut := AffineHalfplane.vertical

private theorem closed_area (t : ℝ) : unitSquareMeasure.real (cut t).closedSide =
    max (min t 1) 0 := by
  have hsq : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc
  have hinter : (cut t).closedSide ∩ unitSquare = Icc 0 (min t 1) ×ˢ Icc 0 1 := by
    ext p
    change (1 * p.1 + 0 * p.2 ≤ t ∧ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)) ↔
      (0 ≤ p.1 ∧ p.1 ≤ min t 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)
    simp only [one_mul, zero_mul, add_zero, le_min_iff]
    tauto
  rw [unitSquareMeasure, measureReal_restrict_apply' hsq, hinter]
  change (volume.prod volume).real (Icc (0 : ℝ) (min t 1) ×ˢ Icc (0 : ℝ) 1) = _
  rw [measureReal_prod_prod, Real.volume_real_Icc, Real.volume_real_Icc]
  norm_num

private noncomputable def corners : Finset (ℝ × ℝ) := {(0, 0), (0, 1)}

private theorem corners_nonempty : corners.Nonempty := ⟨(0, 0), by simp [corners]⟩

private theorem corners_subset : (corners : Set (ℝ × ℝ)) ⊆ unitSquare := by
  intro p hp
  simp only [corners, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> norm_num [unitSquare]

private theorem corners_closed_mass (t : ℝ) :
    rangeMass corners (cut t).closedSide = if 0 ≤ t then 1 else 0 := by
  classical
  by_cases ht : 0 ≤ t
  · norm_num [rangeMass_eq_card_filter, corners, cut, AffineHalfplane.vertical,
      AffineHalfplane.closedSide, Finset.filter_insert, Finset.filter_singleton, ht]
  · simp [rangeMass_eq_card_filter, corners, cut, AffineHalfplane.vertical,
      AffineHalfplane.closedSide, Finset.filter_insert, ht, lt_of_not_ge ht]

private theorem corners_open_mass : rangeMass corners (cut 0).openSide = 0 := by
  classical
  simp [rangeMass_eq_card_filter, corners, cut, AffineHalfplane.vertical,
    AffineHalfplane.openSide, Finset.filter_insert]

private theorem left_open_area : unitSquareMeasure.real (cut 0).openSide = 0 := by
  have hsq : MeasurableSet unitSquare := measurableSet_Icc.prod measurableSet_Icc
  have hinter : (cut 0).openSide ∩ unitSquare = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (lt_irrefl (0 : ℝ)) (lt_of_le_of_lt hp.2.1.1 (by
      simpa [cut, AffineHalfplane.vertical, AffineHalfplane.openSide] using hp.1))
  rw [unitSquareMeasure, measureReal_restrict_apply' hsq, hinter, measureReal_empty]

-- The same orientation with the two boundary conventions gives *different* answers.
example : rangeMass corners (cut 0).closedSide ≠ rangeMass corners (cut 0).openSide := by
  norm_num [corners_closed_mass, corners_open_mass]

private theorem corners_boundary_error : rangeDiscrepancy corners (cut 0).closedSide = 1 := by
  norm_num [rangeDiscrepancy, closed_area, corners_closed_mass]

example : rangeDiscrepancy corners (cut 0).openSide = 0 ∧
    rangeDiscrepancy corners (cut 0).opposite.closedSide = 0 := by
  have spec := halfplaneDiscrepancy_spec corners corners_nonempty corners_subset
  rw [← spec.open_error, rangeDiscrepancy, left_open_area, corners_open_mass]
  norm_num

-- The opposite open side of the closed boundary cut has area one and no sample points.
example : unitSquareMeasure.real (cut 0).opposite.openSide = 1 ∧
    rangeMass corners (cut 0).opposite.openSide = 0 := by
  classical
  rw [AffineHalfplane.openSide_opposite]
  constructor
  · rw [measureReal_compl (cut 0).measurableSet_closedSide, probReal_univ, closed_area]
    norm_num
  · simp [rangeMass_eq_card_filter, corners, cut, AffineHalfplane.vertical,
      AffineHalfplane.closedSide, Finset.filter_insert]

example : halfplaneDiscrepancy corners = 1 := by
  have spec := halfplaneDiscrepancy_spec corners corners_nonempty corners_subset
  have hlower := spec.closed_lub.1 (mem_range_self (cut 0))
  exact le_antisymm spec.bounds.2 (corners_boundary_error ▸ hlower)

-- The first cut misses the square entirely; the second contains it entirely.
example : rangeDiscrepancy corners (cut (-1)).closedSide = 0 ∧
    rangeDiscrepancy corners (cut 2).closedSide = 0 := by
  norm_num [rangeDiscrepancy, closed_area, corners_closed_mass]

-- This cut has nontrivial area and includes exactly one of two interior points.
example : let P : Finset (ℝ × ℝ) := {(1/4, 1/2), (3/4, 1/2)}
    unitSquareMeasure.real (cut (1/2)).closedSide = 1/2 ∧
    rangeMass P (cut (1/2)).closedSide = 1/2 := by
  classical
  dsimp only
  constructor
  · norm_num [closed_area]
  · norm_num [rangeMass_eq_card_filter, cut, AffineHalfplane.vertical, AffineHalfplane.closedSide,
      Finset.filter_insert, Prod.ext_iff]

private noncomputable def oblique : AffineHalfplane :=
  ⟨(1, 1), 1, fun h => one_ne_zero (congrArg Prod.fst h)⟩

private noncomputable def horizontal : AffineHalfplane :=
  ⟨(0, 1), 1, fun h => one_ne_zero (congrArg Prod.snd h)⟩

-- The oblique line `x + y = 1` passes through the corner `(0, 1)`: the closed side keeps it and
-- the open side drops it.
example : rangeMass corners oblique.closedSide = 1 ∧
    rangeMass corners oblique.openSide = 1 / 2 := by
  classical
  constructor <;> norm_num [rangeMass_eq_card_filter, corners, oblique,
    AffineHalfplane.closedSide, AffineHalfplane.openSide, Finset.filter_insert,
    Finset.filter_singleton]

-- The horizontal line `y = 1` behaves the same way on the corner `(0, 1)`.
example : rangeMass corners horizontal.closedSide = 1 ∧
    rangeMass corners horizontal.openSide = 1 / 2 := by
  classical
  constructor <;> norm_num [rangeMass_eq_card_filter, corners, horizontal,
    AffineHalfplane.closedSide, AffineHalfplane.openSide, Finset.filter_insert,
    Finset.filter_singleton]

end HalfplaneDiscrepancyTest
