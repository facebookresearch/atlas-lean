/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.BoxicityTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BoxicityTwoInstance) :
    boxicityTwoDec (bitEncode i) = true ↔ WellFormed i ∧ BoxicityTwoFeasible i := by
  simp [boxicityTwoDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : BoxicityTwoInstance := (2, [(0, 1)])

/-- The two vertices of `edge` are adjacent. -/
private theorem edge_adj : (Graph edge).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The unit squares with lower corners `(0, 0)` and `(1, 0)` touch along a side, so they
represent the single edge (closed rectangles that touch intersect). -/
private theorem edge_feasible : BoxicityTwoFeasible edge := by
  refine ⟨fun v => ((v : ℝ), 0), fun v => ((v : ℝ) + 1, 1), fun v => ?_, fun u v huv => ?_⟩
  · exact Prod.mk_le_mk.2 ⟨by linarith, by norm_num⟩
  · fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact iff_of_true edge_adj ⟨(1, 0), by simp [Prod.le_def]⟩
    · exact iff_of_true edge_adj.symm ⟨(1, 0), by simp [Prod.le_def]⟩
    · exact absurd rfl huv

/-- The decision problem accepts the encoding of `edge`. -/
example : boxicityTwoDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [boxicityTwoDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Two vertices without an edge are represented by disjoint unit squares with lower corners
`(0, 0)` and `(2, 0)`. -/
example : BoxicityTwoFeasible ((2, []) : BoxicityTwoInstance) := by
  refine ⟨fun v => (2 * (v : ℝ), 0), fun v => (2 * (v : ℝ) + 1, 1), fun v => ?_,
    fun u v huv => iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_⟩
  · exact Prod.mk_le_mk.2 ⟨by linarith, by norm_num⟩
  · rintro ⟨p, ⟨h1, h2⟩, h3, h4⟩
    have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have hu := u.isLt
    have hv := v.isLt
    simp only [Prod.le_def] at h1 h2 h3 h4
    have hp1 : 2 * (u : ℝ) ≤ 2 * (v : ℝ) + 1 := by linarith [h1.1, h4.1]
    have hp2 : 2 * (v : ℝ) ≤ 2 * (u : ℝ) + 1 := by linarith [h3.1, h2.1]
    have : (u : ℕ) ≤ v := by
      have : (u : ℝ) < (v : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have : (v : ℕ) ≤ u := by
      have : (v : ℝ) < (u : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    omega

/-- With these squares, two vertices with no edge are not represented: the squares touch. -/
example : ¬ (∀ u v : Fin 2, u ≠ v →
    ((Graph ((2, []) : BoxicityTwoInstance)).Adj u v ↔
      (Set.Icc ((u : ℝ), (0 : ℝ)) ((u : ℝ) + 1, 1) ∩
        Set.Icc ((v : ℝ), (0 : ℝ)) ((v : ℝ) + 1, 1)).Nonempty)) := by
  intro h
  have := (h 0 1 (by decide)).2 ⟨(1, 0), by simp [Prod.le_def]⟩
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- Malformed: a self-loop. Its graph, one vertex, is represented by one square, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BoxicityTwoFeasible ((1, [(0, 0)]) : BoxicityTwoInstance) ∧
    boxicityTwoDec (bitEncode ((1, [(0, 0)]) : BoxicityTwoInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : BoxicityTwoInstance) := by unfold WellFormed; decide
  exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun u v h =>
    absurd (Subsingleton.elim (α := Fin 1) u v) h⟩, by
      simp [boxicityTwoDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the edge listed in both orientations. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : BoxicityTwoInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : boxicityTwoDec [true] = false := by
  have h : bitDecode (α := BoxicityTwoInstance) [true] = none := rfl
  simp [boxicityTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
