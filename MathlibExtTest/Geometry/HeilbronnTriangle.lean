/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.HeilbronnTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Heilbronn's triangle function on the unit square

The examples use `EuclideanGeometry.isLeast_heilbronnTriangle` and
`EuclideanGeometry.abs_orientedTriangleArea_le_half` to check three facts:
$\Delta(n) \le 1/2$ for every $n \ge 3$; $\Delta(3) = 1/2$, with the corners $(0,0)$, $(1,0)$
and $(0,1)$ as the extremal set; and the convention $\Delta(n) = 0$ for $n < 3$.
-/

namespace MathlibExtTest.Geometry.HeilbronnTriangle

open EuclideanGeometry
open scoped EuclideanGeometry EuclideanSpace

/-- For every $n \ge 3$, $\Delta(n) \le 1/2$. -/
theorem heilbronnTriangle_le_half {n : ℕ} (hn : 3 ≤ n) : heilbronnTriangle n ≤ 1 / 2 := by
  refine (isLeast_heilbronnTriangle hn).2 ?_
  intro S hS hsq
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
  exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc,
    abs_orientedTriangleArea_le_half (hsq a ha) (hsq b hb) (hsq c hc)⟩

/-- $\Delta(3) = 1/2$: the corners $(0,0)$, $(1,0)$ and $(0,1)$ of the unit square span a
triangle of unsigned area $1/2$. -/
theorem heilbronnTriangle_three : heilbronnTriangle 3 = 1 / 2 := by
  classical
  refine le_antisymm (heilbronnTriangle_le_half le_rfl) ?_
  have hpq : (!₂[0, 0] : ℝ²) ≠ !₂[1, 0] := by
    intro h
    simpa using congrArg (fun x : ℝ² => x 0) h
  have hpr : (!₂[0, 0] : ℝ²) ≠ !₂[0, 1] := by
    intro h
    simpa using congrArg (fun x : ℝ² => x 1) h
  have hqr : (!₂[1, 0] : ℝ²) ≠ !₂[0, 1] := by
    intro h
    simpa using congrArg (fun x : ℝ² => x 0) h
  have hcard : ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
  have hsq : ∀ x ∈ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Finset ℝ²), ∀ i,
      x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> fin_cases i <;> simp
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, h⟩ :=
    (isLeast_heilbronnTriangle le_rfl).1 _ hcard hsq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    simp_all [orientedTriangleArea_eq_det, Matrix.det_fin_three] <;> norm_num at h <;> linarith

/-- For $n < 3$, the definition gives $\Delta(n) = 0$. -/
theorem heilbronnTriangle_of_lt_three {n : ℕ} (hn : n < 3) : heilbronnTriangle n = 0 := by
  classical
  obtain ⟨S, hS, hsq⟩ : ∃ S : Finset ℝ², S.card = n ∧ ∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
    have hpq : (!₂[0, 0] : ℝ²) ≠ !₂[1, 0] := by
      intro h
      simpa using congrArg (fun x : ℝ² => x 0) h
    interval_cases n
    · exact ⟨∅, rfl, by simp⟩
    · refine ⟨{!₂[0, 0]}, rfl, ?_⟩
      intro p hp i
      rw [Finset.mem_singleton] at hp
      subst hp
      fin_cases i <;> simp
    · refine ⟨{!₂[0, 0], !₂[1, 0]}, Finset.card_pair hpq, ?_⟩
      intro p hp i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> fin_cases i <;> simp
  unfold heilbronnTriangle
  convert Real.sInf_empty with t
  refine ⟨fun ht => ?_, fun h => by simp at h⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, -⟩ := ht S hS hsq
  have := Finset.two_lt_card.2 ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
  exact absurd this (by omega)

end MathlibExtTest.Geometry.HeilbronnTriangle
