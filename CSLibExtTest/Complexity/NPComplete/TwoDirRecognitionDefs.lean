/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoDirRecognitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition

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

/-- The vertical segment from `(0, 0)` to `(0, 1)`. -/
private abbrev vseg : Seg := (ip 0 0, ip 0 1)

private theorem hseg_axis (y : ℕ) : IsAxisSegment (hseg y) := by
  simp [IsAxisSegment, toPoint, RayIntersectionClique.toInt]

private theorem vseg_axis : IsAxisSegment vseg := by
  simp [IsAxisSegment, toPoint, RayIntersectionClique.toInt]

/-- The origin lies on the vertical segment. -/
private theorem vseg_start : ((0 : ℝ), (0 : ℝ)) ∈ segPoints vseg :=
  ⟨0, le_rfl, zero_le_one, by simp [toPoint, RayIntersectionClique.toInt],
    by simp [toPoint, RayIntersectionClique.toInt]⟩

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TwoDirRecognitionInstance) :
    twoDirRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧ TwoDirRecognitionFeasible i := by
  simp [twoDirRecognitionDec, bitDecode_bitEncode]

/-- A single edge is 2-DIR: a horizontal and a vertical segment meeting at the origin. -/
example : twoDirRecognitionDec (bitEncode ((2, [(0, 1)]) : TwoDirRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : TwoDirRecognitionInstance) := by unfold WellFormed; decide
  have hf : TwoDirRecognitionFeasible ((2, [(0, 1)]) : TwoDirRecognitionInstance) := by
    refine ⟨fun v => if v = 0 then hseg 0 else vseg, fun v => ?_, fun u v huv => ?_⟩
    · fin_cases v
      · exact hseg_axis 0
      · exact vseg_axis
    · have hadj : (Graph ((2, [(0, 1)]) : TwoDirRecognitionInstance)).Adj u v := by
        show (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj u v
        simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        revert u v
        decide
      simp only [hadj, true_iff]
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact ⟨_, by simpa using hseg_start 0, by simpa using vseg_start⟩
      · exact ⟨_, by simpa using vseg_start, by simpa using hseg_start 0⟩
      · exact absurd rfl huv
  simp [twoDirRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices are 2-DIR: two horizontal segments at different heights. -/
example : TwoDirRecognitionFeasible ((2, []) : TwoDirRecognitionInstance) := by
  refine ⟨fun v => hseg v, fun v => hseg_axis v, fun u v huv => ?_⟩
  have : ¬ (Graph ((2, []) : TwoDirRecognitionInstance)).Adj u v := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  simp only [this, false_iff]
  exact hseg_disjoint fun h => huv (Fin.ext h)

/-- A representing segment must be horizontal or vertical with distinct endpoints. -/
example : ¬ IsAxisSegment (ip 0 0, ip 1 1) ∧ ¬ IsAxisSegment (ip 0 0, ip 0 0) := by
  constructor <;> simp [IsAxisSegment, toPoint, RayIntersectionClique.toInt]

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : TwoDirRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : twoDirRecognitionDec [true] = false := by
  have h : bitDecode (α := TwoDirRecognitionInstance) [true] = none := rfl
  simp [twoDirRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoDirRecognition
