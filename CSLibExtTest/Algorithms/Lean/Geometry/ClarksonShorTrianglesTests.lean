/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorTriangles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Empty-circle configurations, with interior and boundary sample points -/

open Finset

namespace Cslib.Algorithms.Lean.Geometry.ClarksonShor

noncomputable section

private def X : Finset (ℝ × ℝ) := {(0, 0), (3, 0), (0, 4), (1, 1), (3, 4)}
private def a : X := ⟨(0, 0), by simp [X]⟩
private def b : X := ⟨(3, 0), by simp [X]⟩
private def c : X := ⟨(0, 4), by simp [X]⟩
private def interiorPoint : X := ⟨(1, 1), by simp [X]⟩
private def boundaryPoint : X := ⟨(3, 4), by simp [X]⟩

private theorem ab : a ≠ b := by
  intro h
  have hh := congrArg (fun x : X => x.val.1) h
  norm_num [a, b] at hh

private theorem ac : a ≠ c := by
  intro h
  have hh := congrArg (fun x : X => x.val.2) h
  norm_num [a, c] at hh

private theorem bc : b ≠ c := by
  intro h
  have hh := congrArg (fun x : X => x.val.1) h
  norm_num [b, c] at hh

private def tri : triangleLabels X := ⟨{a, b, c}, mem_powersetCard.mpr ⟨subset_univ _, by
  rw [card_insert_of_notMem (by simp [ab, ac]), card_insert_of_notMem (by simp [bc]),
    card_singleton]⟩⟩

private theorem no_vertex_conflict {p : X} (hp : p ∈ tri.val) : ¬triangleConflict tri.val p := by
  rintro ⟨o, r, _, he, hl⟩
  exact hl.ne (he p hp)

private theorem interior_conflict : triangleConflict tri.val interiorPoint := by
  refine ⟨(3 / 2, 2), 5 / 2, by norm_num, ?_, by norm_num [interiorPoint]⟩
  intro p hp
  change p ∈ ({a, b, c} : Finset X) at hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [a, b, c]

private theorem boundary_not_conflict : ¬triangleConflict tri.val boundaryPoint := by
  rintro ⟨o, r, _, he, hl⟩
  have ha := he a (by simp [tri])
  have hb := he b (by simp [tri])
  have hc := he c (by simp [tri])
  have hn : (o.1 - 3) ^ 2 + (o.2 - 4) ^ 2 = r ^ 2 := by
    dsimp [a, b, c] at ha hb hc
    linear_combination hb + hc - ha
  exact hl.ne hn

-- The same triangle stays active after a circle-boundary point, but not an interior point.
example : tri ∈ (triangleConfigurationSpace X).active (insert boundaryPoint tri.val) ∧
    tri ∉ (triangleConfigurationSpace X).active (insert interiorPoint tri.val) := by
  rw [mem_triangleConfigurationSpace_active_iff, mem_triangleConfigurationSpace_active_iff]
  refine ⟨⟨subset_insert _ _, ?_⟩, fun h => ?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact boundary_not_conflict
    · exact no_vertex_conflict h
  · exact h.2 interiorPoint (mem_insert_self _ _) interior_conflict

-- With fewer than three sample points there cannot be an active triangle.
example : (triangleConfigurationSpace X).active ({a, b} : Finset X) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Δ hΔ
  have hsubset := (mem_triangleConfigurationSpace_active_iff.mp hΔ).1
  have hcard := card_le_card hsubset
  have h3 : Δ.val.card = 3 := (mem_powersetCard.mp Δ.property).2
  rw [h3, card_insert_of_notMem (by simpa only [mem_singleton] using ab),
    card_singleton] at hcard
  omega

-- Five ground points yield ten unordered triples; the dimension is still exactly three.
example : (triangleLabels X).card = 10 ∧ (triangleConfigurationSpace X).dimension = 3 := by
  have hX : X.card = 5 := by
    unfold X
    repeat' rw [card_insert_of_notMem (by norm_num)]
    norm_num
  refine ⟨?_, triangleConfigurationSpace_dimension X (by omega)⟩
  simp [triangleLabels, card_powersetCard, hX, Nat.choose]

end
end Cslib.Algorithms.Lean.Geometry.ClarksonShor
