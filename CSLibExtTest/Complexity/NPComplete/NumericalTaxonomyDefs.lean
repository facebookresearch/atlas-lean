/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NumericalTaxonomyDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy

open MathlibExt.Biology.Phylogenetics.Buneman (IsTreeMetric)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : NumericalTaxonomyInstance) :
    numericalTaxonomyDec (bitEncode i) = true ↔ WellFormed i ∧ NumericalTaxonomyFeasible i := by
  simp [numericalTaxonomyDec, bitDecode_bitEncode]

open MathlibExt.Biology.Phylogenetics.Buneman (FourPointCondition
  isTreeMetric_of_fourPointCondition)

/-- A tree metric vanishes on the diagonal: the trivial walk is a path. -/
private theorem treeMetric_diag {X : Type*} {d : X → X → ℝ} (h : IsTreeMetric d) (x : X) :
    d x x = 0 := by
  obtain ⟨V, _, G, _, w, ι, _, hd⟩ := h
  simpa using hd x x .nil SimpleGraph.Walk.IsPath.nil

/-- A tree metric is symmetric: reverse the path. -/
private theorem treeMetric_symm {X : Type*} {d : X → X → ℝ} (h : IsTreeMetric d) (x y : X) :
    d x y = d y x := by
  obtain ⟨V, _, G, hG, w, ι, _, hd⟩ := h
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path (ι x) (ι y)
  rw [hd x y p hp, hd y x p.reverse hp.reverse, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse]

/-- Two points at distance `1`, and the threshold `Δ`. -/
private abbrev two (Δ : ℕ × ℕ) : NumericalTaxonomyInstance :=
  ([[(0, 1), (1, 1)], [(1, 1), (0, 1)]], Δ)

/-- The discrete metric on the two points. -/
private def discrete (a b : Fin (two (0, 1)).1.length) : ℝ := if a = b then 0 else 1

/-- The two points are a tree with one edge of length `1`, at distance exactly `1`. -/
private theorem two_feasible : NumericalTaxonomyFeasible (two (0, 1)) := by
  have hpts : ∀ a : Fin (two (0, 1)).1.length, a = 0 ∨ a = 1 := by decide
  have h4 : FourPointCondition discrete := by
    intro x y z t
    rcases hpts x with rfl | rfl <;> rcases hpts y with rfl | rfl <;>
      rcases hpts z with rfl | rfl <;> rcases hpts t with rfl | rfl <;> norm_num [discrete]
  refine ⟨discrete, isTreeMetric_of_fourPointCondition _ (fun _ => by simp [discrete])
    (fun _ _ => by simp [discrete, eq_comm]) h4, fun a b hab => by simp [discrete, hab],
    fun a b hab => ?_⟩
  rcases hpts a with rfl | rfl <;> rcases hpts b with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · simp [discrete, entry, ratValue, cell]
  · exact absurd hab (by decide)
  · exact absurd hab (lt_irrefl _)

/-- Three points with `D[0, 1] = D[1, 2] = 1` and `D[0, 2] = 3`. -/
private abbrev three : NumericalTaxonomyInstance :=
  ([[(0, 1), (1, 1), (3, 1)], [(1, 1), (0, 1), (1, 1)], [(3, 1), (1, 1), (0, 1)]], (0, 1))

/-- With `Δ = 0` the tree metric must equal `D` above the diagonal, and `D` violates the
triangle inequality `T[0, 2] ≤ T[0, 1] + T[1, 2]` that the four-point condition implies. -/
private theorem three_infeasible : ¬ NumericalTaxonomyFeasible three := by
  rintro ⟨T, hT, -, hfit⟩
  have hv : ∀ a b : Fin three.1.length, a < b → T a b = entry three a b := fun a b hab => by
    have := hfit a b hab
    simp only [ratValue, Nat.cast_zero, Nat.cast_one, zero_div] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  have h01 := hv 0 1 (by decide)
  have h02 := hv 0 2 (by decide)
  have h12 := hv 1 2 (by decide)
  simp only [entry, ratValue, cell] at h01 h02 h12
  have h4 := hT.fourPointCondition 0 2 1 1
  rw [treeMetric_diag hT, treeMetric_symm hT 2 1] at h4
  norm_num [h01, h02, h12] at h4

/-- The decision problem accepts the encoding of `two (0, 1)`. -/
example : numericalTaxonomyDec (bitEncode (two (0, 1))) = true := by
  have hw : WellFormed (two (0, 1)) := by unfold WellFormed cell; decide
  simp [numericalTaxonomyDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `three`. -/
example : WellFormed three ∧ numericalTaxonomyDec (bitEncode three) = false := by
  refine ⟨by unfold WellFormed cell; decide, ?_⟩
  simp [numericalTaxonomyDec, bitDecode_bitEncode, three_infeasible]

/-- The instance is raw lists: a missing entry reads as `(0, 1)`, the number `0` (`getD`). -/
example : cell (([[]], (0, 1)) : NumericalTaxonomyInstance) 0 0 = (0, 1) := rfl

/-- Convention: a zero denominator gives `0` (division by zero). -/
example : ratValue (1, 0) = 0 := by simp [ratValue]

/-- Malformed: `D` is not symmetric, `D[1, 0] = 2 ≠ 1 = D[0, 1]`. The feasibility predicate
reads only `a < b`, so it alone accepts the instance. -/
example : NumericalTaxonomyFeasible ([[(0, 1), (1, 1)], [(2, 1), (0, 1)]], (0, 1)) ∧
    ¬ WellFormed (([[(0, 1), (1, 1)], [(2, 1), (0, 1)]], (0, 1)) : NumericalTaxonomyInstance) := by
  refine ⟨?_, by unfold WellFormed cell; decide⟩
  obtain ⟨T, hT, hpos, hfit⟩ := two_feasible
  refine ⟨T, hT, hpos, fun a b hab => ?_⟩
  have := hfit a b hab
  have hpts : ∀ a : Fin (two (0, 1)).1.length, a = 0 ∨ a = 1 := by decide
  rcases hpts a with rfl | rfl <;> rcases hpts b with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · simpa [entry, ratValue, cell] using this
  · exact absurd hab (by decide)
  · exact absurd hab (lt_irrefl _)

/-- A lone continuation bit is a truncated instance encoding. -/
example : numericalTaxonomyDec [true] = false := by
  have h : bitDecode (α := NumericalTaxonomyInstance) [true] = none := rfl
  simp [numericalTaxonomyDec, h]

end MetaMathlibExt.Complexity.NPComplete.NumericalTaxonomy
