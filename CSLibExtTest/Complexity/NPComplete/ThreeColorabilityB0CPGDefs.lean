/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityB0CPGDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    threeColorabilityB0CPGDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  simp [threeColorabilityB0CPGDec, bitDecode_bitEncode]

/-- One vertex and no edge, with three colours. -/
private abbrev point : GraphColoringInstance := (1, [], 3)

/-- The complete graph `K₄` with three colours. -/
private abbrev k4 : GraphColoringInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 3)

/-- Grid points embed coordinatewise. -/
example : gridPoint (2, -1) = ((2 : ℝ), (-1 : ℝ)) := by simp [gridPoint]

/-- A single vertex is a `B_0`-CPG graph: one horizontal unit segment. -/
private theorem point_b0cpg : IsB0CPG (Graph point) :=
  ⟨fun _ => (0, 0), fun _ => (1, 0), fun _ => by simp,
    fun u v h => absurd (Subsingleton.elim u v) h, fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- The single vertex is well formed and `3`-colourable; the decision problem accepts it. -/
example : threeColorabilityB0CPGDec (bitEncode point) = true := by
  have hw : WellFormed point := ⟨by unfold GraphColoring.WellFormed; decide, rfl, point_b0cpg⟩
  have hf : GraphColoring.GraphColoringFeasible point := (Graph point).colorable_of_fintype.mono
    (by simp)
  simp [threeColorabilityB0CPGDec, bitDecode_bitEncode, hw, hf]

/-- The far ends of the four unit segments leaving the origin. -/
private abbrev armEnd : Fin 4 → ℤ × ℤ := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- Four unit segments leaving the origin in the four axis directions form a `B_0`-CPG
representation of `K₄`: they pairwise touch at the origin, an endpoint of each, and their
interiors are disjoint. -/
private theorem k4_b0cpg : IsB0CPG (Graph k4) := by
  refine ⟨fun _ => (0, 0), armEnd, fun v => by fin_cases v <;> decide, ?_, fun u v huv => ?_⟩
  · intro u v huv
    rw [Set.disjoint_left]
    rintro x ⟨hxu, hxu'⟩ ⟨hxv, -⟩
    simp only [gridPath, segment_eq_image, Set.mem_image] at hxu hxv
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hxu
    obtain ⟨σ, ⟨hσ0, hσ1⟩, hσ⟩ := hxv
    apply hxu'
    left
    fin_cases u <;> fin_cases v <;>
      simp_all [gridPoint, armEnd, Prod.ext_iff] <;> exact hxu'.1 (by linarith)
  · have hadj : (Graph k4).Adj u v := by
      fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
    simp only [hadj, true_iff]
    exact ⟨(0, 0), left_mem_segment _ _ _, left_mem_segment _ _ _, Or.inl rfl⟩

/-- `K₄` is not `3`-colourable. -/
private theorem k4_not_three : ¬ GraphColoring.GraphColoringFeasible k4 := by
  intro h
  have hadj : ∀ u v : Fin 4, u ≠ v → (Graph k4).Adj u v := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact h.cliqueFree (by decide : 3 < 4) Finset.univ
    ⟨fun x _ y _ hxy => hadj x y hxy, by simp⟩

/-- `K₄` is a well-formed instance, but it is not `3`-colourable; the decision problem rejects
it. -/
example : WellFormed k4 ∧ threeColorabilityB0CPGDec (bitEncode k4) = false :=
  ⟨⟨by unfold GraphColoring.WellFormed; decide, rfl, k4_b0cpg⟩,
    by simp [threeColorabilityB0CPGDec, bitDecode_bitEncode, k4_not_three]⟩

/-- Malformed: the bound must be `3`. The single vertex is `2`-colourable, so the feasibility
predicate accepts it with `K = 2`; the decision problem rejects it. -/
example : GraphColoring.GraphColoringFeasible ((1, [], 2) : GraphColoringInstance) ∧
    threeColorabilityB0CPGDec (bitEncode ((1, [], 2) : GraphColoringInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 2) : GraphColoringInstance) := fun h => absurd h.2.1 (by decide)
  exact ⟨(Graph ((1, [], 2) : GraphColoringInstance)).colorable_of_fintype.mono (by simp),
    by simp [threeColorabilityB0CPGDec, bitDecode_bitEncode, hw]⟩

/-- A representation needs a proper segment: a path whose two ends coincide is rejected. -/
example : ¬ IsB0CPGRepresentation (Graph point) (fun _ => (0, 0)) (fun _ => (0, 0)) :=
  fun h => (h.1 0).1 rfl

/-- A representation needs an axis-parallel segment: a diagonal path is rejected. -/
example : ¬ IsB0CPGRepresentation (Graph point) (fun _ => (0, 0)) (fun _ => (1, 1)) :=
  fun h => by have := (h.1 0).2; simp at this

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilityB0CPGDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [threeColorabilityB0CPGDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityB0CPG
