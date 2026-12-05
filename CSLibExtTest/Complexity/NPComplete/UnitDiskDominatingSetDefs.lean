/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitDiskDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode RatCode.val point)

/-- The point `(x, 0)` for a natural number `x`. -/
private abbrev pt (x : ℕ) : RatCode × RatCode := (((x, 0), 1), ((0, 0), 1))

/-- The points `(0, 0)`, `(1, 0)`, `(3, 0)`: only the first two are within distance `1`. -/
private abbrev pts : List (RatCode × RatCode) := [pt 0, pt 1, pt 3]

private theorem dist_pt (x y : ℕ) : dist (point (pt x)) (point (pt y)) = |(x : ℝ) - y| := by
  simp [point, RatCode.val, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
    Real.sqrt_sq_eq_abs]

private theorem pts_adj (a b : Fin 3) :
    (unitDiskGraph pts).Adj a b ↔ a ≠ b ∧ a.val + b.val = 1 := by
  simp only [unitDiskGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> simp [dist_pt, abs_le] <;> norm_num

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : UnitDiskDominatingSetInstance) :
    unitDiskDominatingSetDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitDiskDominatingSetFeasible i := by
  simp [unitDiskDominatingSetDec, bitDecode_bitEncode]

/-- `{1, 2}` dominates: `1` covers `0`, and `2` covers itself. Accepted with the bound `2`. -/
example : unitDiskDominatingSetDec (bitEncode (pts, 2)) = true := by
  have hw : WellFormed (pts, 2) := by unfold WellFormed; norm_num [RatCode.val]
  have hf : UnitDiskDominatingSetFeasible (pts, 2) := by
    refine ⟨{1, 2}, by decide, fun v => ?_⟩
    fin_cases v
    · exact Or.inr ⟨1, by simp, (pts_adj 1 0).2 (by decide)⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  simp [unitDiskDominatingSetDec, bitDecode_bitEncode, hw, hf]

/-- The point `(3, 0)` is isolated, so a single point cannot dominate: with the bound `1` the
instance is a well-formed no-instance. -/
example : unitDiskDominatingSetDec (bitEncode (pts, 1)) = false := by
  have hf : ¬ UnitDiskDominatingSetFeasible (pts, 1) := by
    rintro ⟨D, hD, hdom⟩
    have h2 : (2 : Fin 3) ∈ D := by
      rcases hdom 2 with h | ⟨u, -, hu⟩
      · exact h
      · obtain ⟨-, h⟩ := (pts_adj u 2).1 hu
        exact absurd h (by fin_cases u <;> decide)
    have h0 : ∃ u ∈ D, u = 0 ∨ u = 1 := by
      rcases hdom 0 with h | ⟨u, hu, hadj⟩
      · exact ⟨0, h, Or.inl rfl⟩
      · refine ⟨u, hu, ?_⟩
        obtain ⟨-, h⟩ := (pts_adj u 0).1 hadj
        fin_cases u
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd h (by decide)
    obtain ⟨u, hu, hu'⟩ := h0
    have hne : u ≠ 2 := by rcases hu' with rfl | rfl <;> decide
    have : ({u, 2} : Finset (Fin 3)) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hne] at this
    change D.card ≤ 1 at hD
    omega
  simp [unitDiskDominatingSetDec, bitDecode_bitEncode, hf]

/-- Points are compared by value: `(1, 1)` over `1` is the point `0` again, so the instance
repeats a point and is malformed. -/
example : ¬ WellFormed ([pt 0, (((1, 1), 1), ((0, 0), 1))], 1) := by
  unfold WellFormed; norm_num [RatCode.val]

/-- A denominator must be positive. -/
example : ¬ WellFormed ([(((0, 0), 0), ((0, 0), 1))], 1) := by
  unfold WellFormed; norm_num

/-- The bound must satisfy `1 ≤ K ≤ |P|`. -/
example : ¬ WellFormed (pts, 0) ∧ ¬ WellFormed (pts, 4) := by
  constructor <;> (unfold WellFormed; norm_num)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitDiskDominatingSetDec [true] = false := by
  have h : bitDecode (α := UnitDiskDominatingSetInstance) [true] = none := rfl
  simp [unitDiskDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet
