/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Order.Floor.DivStep
import MathlibExt.Combinatorics.ContinuousTuranAvoidance
import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound

open MetaMathlibExt MeasureTheory Set

-- There are no avoiding competitors for the empty pattern, even on a nonempty grid.
example : patternEx 2 ∅ = 0 ∧ opx 2 ∅ = 0 :=
  ⟨patternEx_empty 2, opx_empty 2⟩

-- A singleton is contained in any nonempty competitor, leaving only the empty one.
example : patternEx 2 {(3, -1)} = 0 ∧ opx 2 {(3, -1)} = 0 :=
  ⟨patternEx_singleton 2 (3, -1), (osat_singleton_and_opx_singleton 2 (3, -1)).2⟩

-- An exact step of half a unit raises the grid index from zero to one.
example : ⌊(1 / 4 : ℝ) / (1 / 2)⌋₊ = 0 ∧ ⌊(3 / 4 : ℝ) / (1 / 2)⌋₊ = 1 := by
  constructor
  · apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num
  · apply (Nat.floor_eq_iff (by norm_num)).mpr
    norm_num

example : ⌊(1 / 4 : ℝ) / (1 / 2)⌋₊ < ⌊(3 / 4 : ℝ) / (1 / 2)⌋₊ :=
  Nat.floor_div_lt_floor_div_of_add_le (by norm_num) (by norm_num) (by norm_num)

local notation "P" => ({(0, 0), (1 / 2, 0)} : Set (ℝ × ℝ))

-- The one-cell grid cannot contain two distinct points. Its singleton is optimal.
private lemma patternEx_one_test_pattern : patternEx 1 P = 1 := by
  apply le_antisymm (by simpa only [one_pow] using patternEx_le_sq 1 P)
  apply one_le_patternEx_of_nontrivial (by decide)
  refine ⟨(0, 0), by simp, (1 / 2, 0), by simp, ?_⟩
  intro h
  have hfst := congrArg Prod.fst h
  norm_num at hfst

-- Compute the area of a specific avoiding open square without the transference theorem.
example : (1 / 16 : ℝ) ≤ opx 1 P := by
  let I := Ioo (0 : ℝ) (1 / 4)
  have hI : I ⊆ Icc (0 : ℝ) 1 := fun _ hx =>
    ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩
  have hfree : ¬ PointSetContainsPattern (I ×ˢ I) P := by
    apply not_pointSetContainsPattern_of_fst_gap
      (p := (0, 0)) (q := (1 / 2, 0)) (a := 0) (b := 1 / 4)
    · simp
    · simp
    · norm_num
    · norm_num
    · exact fun _ hz => hz.1
  have harea : volume.real (I ×ˢ I) = (1 / 16 : ℝ) := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    norm_num [I, Real.volume_Ioo]
  rw [← harea]
  exact volume_real_le_opx_of_avoids (isOpen_Ioo.prod isOpen_Ioo)
    (prod_mono hI hI) hfree

-- The same pattern also serves as a client of the asymptotic theorem.
example :
    (fun n : ℕ => (patternEx n P : ℝ)) =O[Filter.atTop] (fun n : ℕ => opx n P) :=
  patternEx_isBigO_opx ((Set.finite_singleton _).insert _)

-- Independently upper-bound the unit-square continuous number for two points in one row.
example : opx 1 P ≤ (1 / 2 : ℝ) * (patternEx 1 P : ℝ) := by
  have hcontains : PointSetContainsPattern (Icc (0 : ℝ) (0 + 1 / 2) ×ˢ {0}) P := by
    apply pointSetContainsPattern_iff_monotoneOn.mpr
    refine ⟨id, id, by simp [MonotoneOn], by simp [MonotoneOn], ?_⟩
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> norm_num [Prod.map]
  have h := opx_mono_of_containsPattern 1 hcontains
  rw [opx_horizontal_segment (a := 0) (b := 0) (c := 1 / 2) (by norm_num) (by norm_num)] at h
  simpa only [patternEx_one_test_pattern, Nat.cast_one] using h

example : (fun n : ℕ => opx n P) =O[Filter.atTop] (fun n : ℕ => (patternEx n P : ℝ)) :=
  opx_isBigO_patternEx ((Set.finite_singleton _).insert _)

-- Both bounds hold for this nontrivial pattern along the same natural-number filter.
example : (fun n : ℕ => opx n P) =Θ[Filter.atTop] (fun n : ℕ => (patternEx n P : ℝ)) :=
  opx_isTheta_patternEx ((Set.finite_singleton _).insert _)
