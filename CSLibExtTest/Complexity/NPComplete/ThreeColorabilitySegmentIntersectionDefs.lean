/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SegmentIntersectionClique
  (IntPoint Seg toPoint segPoints)

/-- The integer point `(x, y)`, each coordinate a natural number `a` encoded as `(a, 0)`. -/
private abbrev ip (x y : ℕ) : IntPoint := ((x, 0), (y, 0))

/-- The horizontal segment from `(0, y)` to `(1, y)`. -/
private abbrev hseg (y : ℕ) : Seg := (ip 0 y, ip 1 y)

/-- A point of the horizontal segment at height `y` has second coordinate `y`. -/
private theorem hseg_snd {y : ℕ} {p : ℝ × ℝ} (h : p ∈ segPoints (hseg y)) : p.2 = y := by
  obtain ⟨t, -, -, -, h2⟩ := h
  simpa [toPoint, RayIntersectionClique.toInt] using h2

/-- The left end `(0, y)` lies on the horizontal segment at height `y`. -/
private theorem hseg_start (y : ℕ) : ((0 : ℝ), (y : ℝ)) ∈ segPoints (hseg y) :=
  ⟨0, le_rfl, zero_le_one, by simp [toPoint, RayIntersectionClique.toInt],
    by simp [toPoint, RayIntersectionClique.toInt]⟩

/-- Horizontal segments at different heights are disjoint. -/
private theorem hseg_disjoint {y y' : ℕ} (h : y ≠ y') :
    ¬ (segPoints (hseg y) ∩ segPoints (hseg y')).Nonempty := by
  rintro ⟨p, h₁, h₂⟩
  have := (hseg_snd h₁).symm.trans (hseg_snd h₂)
  exact h (by exact_mod_cast this)

/-- The four segments through the origin: horizontal, vertical and the two diagonals, from
`(-a, -b)` to `(a, b)`. -/
private abbrev star : ThreeColorabilitySegmentIntersectionInstance :=
  [(((0, 1), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (0, 1)), ((0, 0), (1, 0))),
    (((0, 1), (0, 1)), ((1, 0), (1, 0))), (((0, 1), (1, 0)), ((1, 0), (0, 1)))]

/-- Each of the four segments has the origin as its midpoint. -/
private theorem star_origin (k : Fin 4) : ((0 : ℝ), (0 : ℝ)) ∈ segPoints (star.get k) := by
  fin_cases k <;> refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, ?_, ?_⟩ <;>
    norm_num [toPoint, RayIntersectionClique.toInt]

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ThreeColorabilitySegmentIntersectionInstance) :
    threeColorabilitySegmentIntersectionDec (bitEncode i) = true ↔
      WellFormed i ∧ ThreeColorabilitySegmentIntersectionFeasible i := by
  simp [threeColorabilitySegmentIntersectionDec, bitDecode_bitEncode]

/-- Two disjoint horizontal segments give a graph with no edge, which is 3-colorable:
accepted. -/
example : threeColorabilitySegmentIntersectionDec (bitEncode [hseg 0, hseg 1]) = true := by
  have hw : WellFormed [hseg 0, hseg 1] := by
    refine ⟨?_, ?_⟩
    · intro σ hσ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl <;> simp [toPoint, RayIntersectionClique.toInt]
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      intro h
      have := hseg_start 0
      rw [h] at this
      exact absurd (hseg_snd this) (by norm_num)
  have hf : ThreeColorabilitySegmentIntersectionFeasible [hseg 0, hseg 1] :=
    (Graph [hseg 0, hseg 1]).colorable_of_fintype.mono (by simp)
  simp [threeColorabilitySegmentIntersectionDec, bitDecode_bitEncode, hw, hf]

/-- Four segments through one point pairwise intersect, so their graph is `K_4` and is not
3-colorable: rejected. -/
example : threeColorabilitySegmentIntersectionDec (bitEncode star) = false := by
  have hf : ¬ ThreeColorabilitySegmentIntersectionFeasible star := by
    intro h
    have hc := SimpleGraph.Colorable.cliqueFree (m := 4) h (by decide)
    refine hc Finset.univ ⟨fun x _ y _ hxy => ?_, by simp⟩
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, Or.inl ⟨_, star_origin x, star_origin y⟩⟩
  simp [threeColorabilitySegmentIntersectionDec, bitDecode_bitEncode, hf]

/-- A segment needs distinct endpoints, and a segment listed twice is malformed. -/
example : ¬ WellFormed [(ip 0 0, ip 0 0)] ∧ ¬ WellFormed [hseg 0, hseg 0] := by
  refine ⟨fun h => h.1 (ip 0 0, ip 0 0) (by simp) rfl, fun h => ?_⟩
  have := h.2
  simp at this

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : threeColorabilitySegmentIntersectionDec [true] = false := by
  have h : bitDecode (α := ThreeColorabilitySegmentIntersectionInstance) [true] = none := rfl
  simp [threeColorabilitySegmentIntersectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
