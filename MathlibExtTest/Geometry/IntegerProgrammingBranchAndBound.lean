/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.IntegerProgrammingBranchAndBound

/-!
# Tests for integer branch and bound and Chvátal–Gomory cuts

The one-dimensional oracle independently solves each real relaxation by intersecting intervals.
The root relaxation has a negative fractional optimum in both search examples; one root has a
unique integer optimizer, and the other is integer-infeasible despite being real-feasible.
-/

open MathlibExt.Geometry.IntegerProgramming

private def signedBox : Box 1 := ⟨fun _ ↦ -2, fun _ ↦ 1⟩

private noncomputable def halfPoint : Fin 1 → ℝ := fun _ ↦ -1 / 2

private theorem halfPoint_mem : signedBox.Contains halfPoint := by
  intro j
  norm_num [signedBox, halfPoint]

private theorem floor_halfPoint : ⌊halfPoint 0⌋ = -1 := by
  change ⌊(-1 / 2 : ℝ)⌋ = -1
  norm_num

/-- The signed split at `-1/2` cuts between `-1` and `0`, with no shared lattice point. -/
example : Disjoint (signedBox.splitLE 0 (-1)).points (signedBox.splitGE 0 (-1)).points ∧
    (signedBox.splitLE 0 (-1)).points ∪ (signedBox.splitGE 0 (-1)).points = signedBox.points ∧
    (signedBox.splitLE 0 (-1)).points ⊂ signedBox.points ∧
    (signedBox.splitGE 0 (-1)).points ⊂ signedBox.points := by
  have hf : (⌊halfPoint 0⌋ : ℝ) ≠ halfPoint 0 := by
    rw [floor_halfPoint]
    norm_num [halfPoint]
  simpa only [floor_halfPoint] using (Box.split_fractional halfPoint_mem hf).2

/-- Independently inspect the child bounds at the two adjacent lattice points. -/
example : (fun _ ↦ (-1 : ℤ)) ∈ (signedBox.splitLE 0 (-1)).points ∧
    (fun _ ↦ (-1 : ℤ)) ∉ (signedBox.splitGE 0 (-1)).points ∧
    (fun _ ↦ (0 : ℤ)) ∉ (signedBox.splitLE 0 (-1)).points ∧
    (fun _ ↦ (0 : ℤ)) ∈ (signedBox.splitGE 0 (-1)).points := by
  simp only [Box.mem_points_iff, Box.Contains, toReal, Box.splitLE, Box.splitGE, signedBox]
  have h (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  norm_num [h, Function.update_self]

private def intervalRegion (lo hi : ℝ) : Set (Fin 1 → ℝ) := {x | lo ≤ x 0 ∧ x 0 ≤ hi}

private noncomputable def intervalOracle (lo hi : ℝ) (B : Box 1) :
    Relaxation (intervalRegion lo hi) (fun _ ↦ 1) B := by
  classical
  let top := min (B.upper 0 : ℝ) hi
  by_cases h : max (B.lower 0 : ℝ) lo ≤ top
  · refine .optimal (fun _ ↦ top) ⟨(le_max_right _ _).trans h, min_le_right _ _⟩ ?_ ?_
    · intro j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact ⟨(le_max_left _ _).trans h, min_le_left _ _⟩
    · intro x hx hb
      have htop : x 0 ≤ top := le_min (hb 0).2 hx.2
      simpa only [dotProduct, Fin.sum_univ_one, one_mul] using htop
  · refine .infeasible fun x hx hb ↦ h ?_
    exact (max_le (hb 0).1 hx.1).trans (le_min (hb 0).2 hx.2)

/-- A negative fractional root bound, an attainable `-1`, and a real-infeasible right child. -/
example : branchAndBound signedBox (intervalOracle (-10) (-1 / 2)) = some (fun _ ↦ -1) := by
  let y : Fin 1 → ℤ := fun _ ↦ -1
  have hyB : y ∈ signedBox.points := Box.mem_points_iff.mpr (by
    intro j
    norm_num [signedBox, toReal, y])
  have hys : toReal y ∈ intervalRegion (-10) (-1 / 2) := by
    change (-10 : ℝ) ≤ ((-1 : ℤ) : ℝ) ∧ ((-1 : ℤ) : ℝ) ≤ -1 / 2
    norm_num
  have hspec := branchAndBound_correct signedBox (intervalOracle (-10) (-1 / 2))
  cases hresult : branchAndBound signedBox (intervalOracle (-10) (-1 / 2)) with
  | none =>
      rw [hresult] at hspec
      exact (hspec y hyB hys).elim
  | some z =>
      rw [hresult] at hspec
      obtain ⟨_, hz, hmax⟩ := hspec
      have hlo : (-1 : ℤ) ≤ z 0 := by
        have h := hmax y hyB hys
        simpa [dotProduct, Fin.sum_univ_one, toReal, y] using (Int.cast_le.mp (by
          simpa only [dotProduct, Fin.sum_univ_one, one_mul, toReal, y] using h) :
            (-1 : ℤ) ≤ z 0)
      have hhi : z 0 ≤ -1 := by
        have h : (z 0 : ℝ) ≤ -1 / 2 := hz.2
        have h' := Int.le_floor.mpr h
        norm_num at h'
        exact h'
      congr 1
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact le_antisymm hhi hlo

/-- Feasible over the reals, but both integer children of the split are real-infeasible. -/
example : branchAndBound signedBox (intervalOracle (-1 / 2) (-1 / 2)) = none := by
  have hspec := branchAndBound_correct signedBox (intervalOracle (-1 / 2) (-1 / 2))
  cases hresult : branchAndBound signedBox (intervalOracle (-1 / 2) (-1 / 2)) with
  | none => rfl
  | some z =>
      rw [hresult] at hspec
      have hz : (-1 / 2 : ℝ) ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ -1 / 2 := hspec.2.1
      have hlow := Int.ceil_le.mpr hz.1
      have hhigh := Int.le_floor.mpr hz.2
      norm_num at hlow hhigh
      omega

/-- Two positive weights make an integral aggregate row even though neither weighted row has
integral coefficients. The aggregate RHS is `-1/2`, so the valid integer RHS is `-1`. -/
example (x : Fin 1 → ℤ) (h₀ : (x 0 : ℝ) ≤ -1 / 2)
    (h₁ : 3 * (x 0 : ℝ) ≤ -3 / 2) : x 0 ≤ -1 := by
  let A : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 3]
  let b : Fin 2 → ℝ := ![-1 / 2, -3 / 2]
  have h := chvatalGomory_valid A b (fun _ ↦ 1 / 4) (fun _ ↦ 1) x
    (by intro i; norm_num) (by
      intro i
      fin_cases i
      · simpa [A, b, dotProduct, Fin.sum_univ_one, toReal] using h₀
      · simpa [A, b, dotProduct, Fin.sum_univ_one, toReal] using h₁)
    (by intro j; norm_num [A, Fin.sum_univ_two])
  norm_num [dotProduct, b, Fin.sum_univ_one, Fin.sum_univ_two] at h
  exact h
