/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescenceDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The origin as the only point, bound `1`. -/
private abbrev atOrigin : RectilinearSteinerArborescenceInstance := ([(0, 0)], 1)

example (i : RectilinearSteinerArborescenceInstance) :
    rectilinearSteinerArborescenceDec (bitEncode i) = true ↔
      WellFormed i ∧ RectilinearSteinerArborescenceFeasible i := by
  simp [rectilinearSteinerArborescenceDec, bitDecode_bitEncode]

/-- The empty edge list has the origin as its only vertex and is an arborescence rooted there. -/
private theorem empty_isRSA : IsRSA [(0, 0)] [] := by
  refine ⟨by simp, List.nodup_nil, fun e he => by simp at he, ⟨@Quiver.arborescenceMk
    (vertices []) (edgeQuiver []) (origin []) (fun _ => 0) (fun _ _ e => absurd e.down (by simp))
    (fun _ _ _ e => absurd e.down (by simp)) (fun b => Or.inl (Subtype.ext ?_)), rfl⟩, ?_⟩
  · rcases b.2 with h | ⟨e, he, -⟩
    · exact h
    · simp at he
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact Or.inl (by simp)

private theorem atOrigin_feasible : RectilinearSteinerArborescenceFeasible atOrigin :=
  ⟨[], empty_isRSA, by simp⟩

/-- A horizontal edge to the right and a vertical edge upward are rectilinear; a leftward edge
is not. -/
example : IsRectilinearEdge ((0, 0), (1, 0)) ∧ IsRectilinearEdge ((1, 0), (1, 1)) ∧
    ¬ IsRectilinearEdge ((1, 0), (0, 0)) := by
  unfold IsRectilinearEdge; norm_num

/-- The edge from `(a, b)` to `(c, d)` has length `(c - a) + (d - b)`. -/
example : edgeLength ((1, 0), (1, 3)) = 3 := by unfold edgeLength; norm_num

/-- Two edges that meet only at their shared endpoint `(1, 0)` do not cross. -/
example : NonCrossing [((0, 0), (1, 0)), ((1, 0), (1, 1))] := by
  have key : ∀ p : ℝ × ℝ, p ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 0) → p ∈ segment ℝ (1, 0) (1, 1) →
      p = (1, 0) := by
    rintro p ⟨a, b, -, hb, hab, rfl⟩ ⟨c, d, -, hd, hcd, h⟩
    simp only [Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
    constructor <;> nlinarith
  intro e he e' he' hne p ⟨hp, hp'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact absurd rfl hne
  · rw [key p hp hp']; simp
  · rw [key p hp' hp]; simp
  · exact absurd rfl hne

/-- Two edges crossing at `(1, 1)`, the midpoint of both, cross in their interiors. -/
example : ¬ NonCrossing [((0, 1), (2, 1)), ((1, 0), (1, 2))] := by
  intro h
  have m1 : ((1 : ℝ), (1 : ℝ)) ∈ segment ℝ ((0 : ℝ), (1 : ℝ)) (2, 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have m2 : ((1 : ℝ), (1 : ℝ)) ∈ segment ℝ ((1 : ℝ), (0 : ℝ)) (1, 2) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  have := h (((0 : ℝ), (1 : ℝ)), ((2 : ℝ), (1 : ℝ))) (by simp)
    (((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (2 : ℝ))) (by simp) (by norm_num) ⟨m1, m2⟩
  simp at this

/-- The decision problem accepts the encoding of `atOrigin`. -/
example : rectilinearSteinerArborescenceDec (bitEncode atOrigin) = true := by
  have hw : WellFormed atOrigin := by unfold WellFormed; decide
  simp [rectilinearSteinerArborescenceDec, bitDecode_bitEncode, hw, atOrigin_feasible]

/-- Malformed: the bound `0`, although the origin needs no edge. -/
example : RectilinearSteinerArborescenceFeasible (([(0, 0)], 0) :
      RectilinearSteinerArborescenceInstance) ∧
    rectilinearSteinerArborescenceDec (bitEncode (([(0, 0)], 0) :
      RectilinearSteinerArborescenceInstance)) = false := by
  have hw : ¬ WellFormed (([(0, 0)], 0) : RectilinearSteinerArborescenceInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[], empty_isRSA, by simp⟩,
    by simp [rectilinearSteinerArborescenceDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectilinearSteinerArborescenceDec [true] = false := by
  have h : bitDecode (α := RectilinearSteinerArborescenceInstance) [true] = none := rfl
  simp [rectilinearSteinerArborescenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
