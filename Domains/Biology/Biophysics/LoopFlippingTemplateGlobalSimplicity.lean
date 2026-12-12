/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateColumnSimplicity

/-!
# Global frame arcs for loop-flipping templates

This file decomposes the closed template into six source-shaped arcs and proves exact coordinate
regions for their pairwise intersection analysis.
-/

@[expose] public section

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open TemplateGeometry MathlibExt.Topology.PolygonalArc

/-- Bottom height of the red loop column.

Source: derived here. -/
noncomputable def redBottom (c : Configuration) : ℝ := 1 - 2 * (boxSize c.red : ℝ)

/-- Bottom height of the green loop column.

Source: derived here. -/
noncomputable def greenBottom (c : Configuration) : ℝ := 1 - 2 * (boxSize c.green : ℝ)

theorem frame_heights (c : Configuration) :
    lowerFrameY c = upperFrameY c - 1 ∧ upperFrameY c + 1 ≤ redBottom c ∧ redBottom c ≤ 1 ∧
      upperFrameY c + 1 ≤ greenBottom c ∧ greenBottom c ≤ 1 := by
  have hr : (boxSize c.red : ℝ) ≤ frameSize c := by exact_mod_cast le_max_left _ _
  have hg : (boxSize c.green : ℝ) ≤ frameSize c := by exact_mod_cast le_max_right _ _
  have h0r : (0 : ℝ) ≤ boxSize c.red := by positivity
  have h0g : (0 : ℝ) ≤ boxSize c.green := by positivity
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [upperFrameY, redBottom, greenBottom] <;> linarith

theorem crossingDepth_cases (e : Crossing) : crossingDepth e = 1 ∨ crossingDepth e = -1 := by
  cases e <;> simp [crossingDepth]

/-- Red frame together with its connector to the left column.

Source: derived here. -/
noncomputable def redFrameArc (c : Configuration) : List R3 :=
  redFrame c ++ [BraidClosure.mkR3 (-3) (redBottom c) 0]

/-- Left column together with its connector to the upper frame.

Source: derived here. -/
noncomputable def leftColumnArc (c : Configuration) : List R3 :=
  leftColumn c.red ++ [BraidClosure.mkR3 (-1) (upperFrameY c) 0]

/-- Upper connector to the right column.

Source: derived here. -/
noncomputable def upperConnectorArc (c : Configuration) : List R3 :=
  [BraidClosure.mkR3 (-1) (upperFrameY c) 0, BraidClosure.mkR3 1 (upperFrameY c) 0,
    BraidClosure.mkR3 1 (greenBottom c) 0]

/-- Right column together with its connector to the black frame.

Source: derived here. -/
noncomputable def rightColumnArc (c : Configuration) : List R3 :=
  rightColumn c.green ++ [BraidClosure.mkR3 3 (lowerFrameY c) 0]

/-- Black frame together with its connector to the blue arc.

Source: derived here. -/
noncomputable def blackFrameArc (c : Configuration) : List R3 :=
  blackFrame c ++ [BraidClosure.mkR3 (-7) 5 0]

/-- Blue arc together with the closing edge.

Source: derived here. -/
noncomputable def blueClosingArc (c : Configuration) : List R3 :=
  [BraidClosure.mkR3 (-7) 5 0, BraidClosure.mkR3 7 5 0, BraidClosure.mkR3 7 (lowerFrameY c - 3) 0]

theorem redFrameArc_isArc (c : Configuration) : IsArc (redFrameArc c) := by
  obtain ⟨hL, hr, -, -, -⟩ := frame_heights c
  apply isArc_of_strictMono (fun p : R3 => p 1 - p 0) (affine_sub 1 0)
  norm_num [redFrameArc, redFrame, hL]
  and_intros <;> linarith

theorem upperConnectorArc_isArc (c : Configuration) : IsArc (upperConnectorArc c) := by
  obtain ⟨-, -, -, hg, -⟩ := frame_heights c
  apply isArc_of_strictMono (fun p : R3 => p 0 + p 1) (affine_add 0 1)
  simp [upperConnectorArc]
  linarith

theorem blackFrameArc_isArc (c : Configuration) : IsArc (blackFrameArc c) := by
  obtain ⟨hL, -, -, -, -⟩ := frame_heights c
  have hU : upperFrameY c ≤ 0 := by
    simp only [upperFrameY]
    have : (0 : ℝ) ≤ frameSize c := by positivity
    linarith
  apply isArc_of_strictMono (fun p : R3 => p 1 - p 0) (affine_sub 1 0)
  norm_num [blackFrameArc, blackFrame, hL]
  and_intros <;> linarith

theorem blueClosingArc_isArc (c : Configuration) : IsArc (blueClosingArc c) := by
  obtain ⟨hL, -, -, -, -⟩ := frame_heights c
  have hU : upperFrameY c ≤ 0 := by
    simp only [upperFrameY]
    have : (0 : ℝ) ≤ frameSize c := by positivity
    linarith
  apply isArc_of_strictMono (fun p : R3 => p 0 - p 1) (affine_sub 0 1)
  simp [blueClosingArc, hL]
  linarith

theorem rightColumn_length (l : Loop) : (rightColumn l).length = 4 * boxSize l + 13 := by
  simp [rightColumn, columnStrand_length, orientedCap_length]
  omega

theorem leftColumn_length (l : Loop) : (leftColumn l).length = 4 * boxSize l + 13 := by
  simp [leftColumn, rightColumn_length]

theorem rightColumn_getElem_zero (l : Loop) :
    (rightColumn l)[0]'(by simp [rightColumn_length]) =
      BraidClosure.mkR3 1 (1 - 2 * (boxSize l : ℝ)) 0 := by
  have h := rightColumn_head? l
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [rightColumn_length])] at h
  rw [Option.some.inj h]
  simp [strandBottom, rightLane]

theorem rightColumn_getElem_last (l : Loop) :
    (rightColumn l)[(rightColumn l).length - 1]'(by simp [rightColumn_length]) =
      BraidClosure.mkR3 3 (1 - 2 * (boxSize l : ℝ)) 0 := by
  have h := rightColumn_getLast? l
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [rightColumn_length])] at h
  rw [Option.some.inj h]
  simp [strandBottom, rightLane]

theorem leftColumn_getElem_zero (l : Loop) :
    (leftColumn l)[0]'(by simp [leftColumn_length]) =
      BraidClosure.mkR3 (-3) (1 - 2 * (boxSize l : ℝ)) 0 := by
  have h := leftColumn_head? l
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [leftColumn_length])] at h
  rw [Option.some.inj h]
  simp [halfTurn, scaleDepth, strandBottom, rightLane]

theorem leftColumn_getElem_last (l : Loop) :
    (leftColumn l)[(leftColumn l).length - 1]'(by simp [leftColumn_length]) =
      BraidClosure.mkR3 (-1) (1 - 2 * (boxSize l : ℝ)) 0 := by
  have h := leftColumn_getLast? l
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [leftColumn_length])] at h
  rw [Option.some.inj h]
  simp [halfTurn, scaleDepth, strandBottom, rightLane]

/-- A vertical connector at fixed `x` and zero depth is an arc.

Source: derived here. -/
theorem connector_isArc {x a b : ℝ} (h : b < a) :
    IsArc [BraidClosure.mkR3 x a 0, BraidClosure.mkR3 x b 0] := by
  apply isArc_of_strictMono (fun p : R3 => -p 1) (fun p q u => by rw [coord_lineMap]; ring)
  simp [h]

theorem connector_region {x a b : ℝ} (h : b ≤ a) {p : R3}
    (hp : p ∈ pathSet [BraidClosure.mkR3 x a 0, BraidClosure.mkR3 x b 0]) :
    p 0 = x ∧ p 2 = 0 ∧ b ≤ p 1 ∧ p 1 ≤ a := by
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  simp only [coord_lineMap]
  simp only [List.getElem_cons_zero, Fin.isValue, mkR3_apply_zero, zero_add,
    List.getElem_cons_succ, mkR3_apply_two, mul_zero, add_zero, mkR3_apply_one, true_and]
  refine ⟨by ring, by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩

theorem leftColumnArc_eq (c : Configuration) :
    leftColumnArc c = leftColumn c.red ++
      [BraidClosure.mkR3 (-1) (redBottom c) 0, BraidClosure.mkR3 (-1) (upperFrameY c) 0].tail :=
  rfl

theorem rightColumnArc_eq (c : Configuration) :
    rightColumnArc c = rightColumn c.green ++
      [BraidClosure.mkR3 3 (greenBottom c) 0, BraidClosure.mkR3 3 (lowerFrameY c) 0].tail :=
  rfl

theorem leftColumnArc_isArc (c : Configuration) : IsArc (leftColumnArc c) := by
  obtain ⟨hL, hr, -, -, -⟩ := frame_heights c
  have hlen := leftColumn_length c.red
  rw [leftColumnArc_eq]
  apply (leftColumn_isArc c.red).append_tail (connector_isArc (by linarith)) (by omega)
    (by simp) (by rw [leftColumn_getElem_last]; rfl)
  intro p hp hq
  obtain ⟨hx, hz, hy1, hy2⟩ := connector_region (by linarith) hq
  obtain ⟨-, -, hy3, -, -⟩ := leftColumn_box hp
  simp only [List.getElem_cons_zero]
  exact eq_mkR3_of_coords hx (by simp only [redBottom] at hy2 ⊢; linarith) hz

theorem rightColumnArc_isArc (c : Configuration) : IsArc (rightColumnArc c) := by
  obtain ⟨hL, -, -, hg, -⟩ := frame_heights c
  have hlen := rightColumn_length c.green
  rw [rightColumnArc_eq]
  apply (rightColumn_isArc c.green).append_tail (connector_isArc (by linarith)) (by omega)
    (by simp) (by rw [rightColumn_getElem_last]; rfl)
  intro p hp hq
  obtain ⟨hx, hz, hy1, hy2⟩ := connector_region (by linarith) hq
  obtain ⟨-, -, hy3, -, -⟩ := rightColumn_box hp
  simp only [List.getElem_cons_zero]
  exact eq_mkR3_of_coords hx (by simp only [greenBottom] at hy2 ⊢; linarith) hz

theorem leftColumnArc_region (c : Configuration) {p : R3} (hp : p ∈ pathSet (leftColumnArc c)) :
    (-3 ≤ p 0 ∧ p 0 ≤ -1 ∧ redBottom c ≤ p 1 ∧ -1 ≤ p 2 ∧ p 2 ≤ 1 ∧ (p 1 = 5 → p 2 ≠ 0)) ∨
      (p 0 = -1 ∧ p 2 = 0 ∧ upperFrameY c ≤ p 1 ∧ p 1 ≤ redBottom c) := by
  obtain ⟨hL, hr, -, -, -⟩ := frame_heights c
  have hlen := leftColumn_length c.red
  rw [leftColumnArc_eq] at hp
  rcases pathSet_append_tail (by omega) (by simp) (by rw [leftColumn_getElem_last]; rfl) hp with
    hp | hp
  · left
    obtain ⟨h1, h2, h3, h4, h5⟩ := leftColumn_box hp
    exact ⟨h1, h2, h3, h4, h5, fun h => leftColumn_five hp h⟩
  · right
    exact connector_region (by linarith) hp

theorem rightColumnArc_region (c : Configuration) {p : R3} (hp : p ∈ pathSet (rightColumnArc c)) :
    (1 ≤ p 0 ∧ p 0 ≤ 3 ∧ greenBottom c ≤ p 1 ∧ -3 ≤ p 2 ∧ p 2 ≤ 3 ∧ (p 1 = 5 → p 2 ≠ 0)) ∨
      (p 0 = 3 ∧ p 2 = 0 ∧ lowerFrameY c ≤ p 1 ∧ p 1 ≤ greenBottom c) := by
  obtain ⟨hL, -, -, hg, -⟩ := frame_heights c
  have hlen := rightColumn_length c.green
  rw [rightColumnArc_eq] at hp
  rcases pathSet_append_tail (by omega) (by simp) (by rw [rightColumn_getElem_last]; rfl) hp with
    hp | hp
  · left
    obtain ⟨h1, h2, h3, h4, h5⟩ := rightColumn_box hp
    exact ⟨h1, h2, h3, h4, h5, fun h => rightColumn_five hp h⟩
  · right
    exact connector_region (by linarith) hp

theorem redFrameArc_region (c : Configuration) {p : R3} (hp : p ∈ pathSet (redFrameArc c)) :
    (p 1 = lowerFrameY c - 3 ∧ p 2 = 0 ∧ 3 ≤ p 0 ∧ p 0 ≤ 7) ∨
    (p 0 + 2 * p 1 = 2 * lowerFrameY c - 3 ∧
      2 * p 2 = -crossingDepth c.crossing * (3 - p 0) ∧ 1 ≤ p 0 ∧ p 0 ≤ 3) ∨
    (p 0 + 2 * p 1 = 2 * lowerFrameY c - 3 ∧ p 2 = -crossingDepth c.crossing ∧
      -1 ≤ p 0 ∧ p 0 ≤ 1) ∨
    (p 0 + 2 * p 1 = 2 * lowerFrameY c - 3 ∧
      2 * p 2 = -crossingDepth c.crossing * (p 0 + 3) ∧ -3 ≤ p 0 ∧ p 0 ≤ -1) ∨
    (p 0 = -3 ∧ p 2 = 0 ∧ lowerFrameY c ≤ p 1 ∧ p 1 ≤ redBottom c) := by
  obtain ⟨hL, hr, -, -, -⟩ := frame_heights c
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  obtain ⟨hu0, hu1⟩ := hu
  have hi' : i < 5 := by simp [redFrameArc, redFrame] at hi; omega
  have hpos : 0 ≤ redBottom c - lowerFrameY c := by linarith
  simp only [coord_lineMap]
  interval_cases i
  · left
    norm_num [redFrameArc, redFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; left
    norm_num [redFrameArc, redFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; left
    norm_num [redFrameArc, redFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; right; left
    norm_num [redFrameArc, redFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; right; right
    norm_num [redFrameArc, redFrame]
    and_intros <;> first
    | ring1
    | nlinarith [mul_nonneg hu0 hpos, mul_nonneg (sub_nonneg.mpr hu1) hpos]

theorem upperConnectorArc_region (c : Configuration) {p : R3}
    (hp : p ∈ pathSet (upperConnectorArc c)) :
    (p 1 = upperFrameY c ∧ p 2 = 0 ∧ -1 ≤ p 0 ∧ p 0 ≤ 1) ∨
    (p 0 = 1 ∧ p 2 = 0 ∧ upperFrameY c ≤ p 1 ∧ p 1 ≤ greenBottom c) := by
  obtain ⟨-, -, -, hg, -⟩ := frame_heights c
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  obtain ⟨hu0, hu1⟩ := hu
  have hi' : i < 2 := by simp [upperConnectorArc] at hi; omega
  have hpos : 0 ≤ greenBottom c - upperFrameY c := by linarith
  simp only [coord_lineMap]
  interval_cases i
  · left
    norm_num [upperConnectorArc]
    and_intros <;> first | ring1 | nlinarith
  · right
    norm_num [upperConnectorArc]
    and_intros <;> nlinarith [mul_nonneg hu0 hpos, mul_nonneg (sub_nonneg.mpr hu1) hpos]

theorem blackFrameArc_region (c : Configuration) {p : R3} (hp : p ∈ pathSet (blackFrameArc c)) :
    (2 * p 1 - p 0 = 2 * lowerFrameY c - 3 ∧
      2 * p 2 = crossingDepth c.crossing * (3 - p 0) ∧ 1 ≤ p 0 ∧ p 0 ≤ 3) ∨
    (2 * p 1 - p 0 = 2 * lowerFrameY c - 3 ∧ p 2 = crossingDepth c.crossing ∧
      -1 ≤ p 0 ∧ p 0 ≤ 1) ∨
    (2 * p 1 - p 0 = 2 * lowerFrameY c - 3 ∧
      2 * p 2 = crossingDepth c.crossing * (p 0 + 3) ∧ -3 ≤ p 0 ∧ p 0 ≤ -1) ∨
    (p 1 = lowerFrameY c - 3 ∧ p 2 = 0 ∧ -7 ≤ p 0 ∧ p 0 ≤ -3) ∨
    (p 0 = -7 ∧ p 2 = 0 ∧ lowerFrameY c - 3 ≤ p 1 ∧ p 1 ≤ 5) := by
  obtain ⟨hL, hr, -, -, -⟩ := frame_heights c
  have hU : upperFrameY c ≤ 0 := by
    simp only [upperFrameY]
    have : (0 : ℝ) ≤ frameSize c := by positivity
    linarith
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  obtain ⟨hu0, hu1⟩ := hu
  have hi' : i < 5 := by simp [blackFrameArc, blackFrame] at hi; omega
  have hpos : 0 ≤ 5 - (lowerFrameY c - 3) := by linarith
  simp only [coord_lineMap]
  interval_cases i
  · left
    norm_num [blackFrameArc, blackFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; left
    norm_num [blackFrameArc, blackFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; left
    norm_num [blackFrameArc, blackFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; right; left
    norm_num [blackFrameArc, blackFrame]
    and_intros <;> first | ring1 | nlinarith
  · right; right; right; right
    norm_num [blackFrameArc, blackFrame]
    and_intros <;> first
    | ring1
    | nlinarith [mul_nonneg hu0 hpos, mul_nonneg (sub_nonneg.mpr hu1) hpos]

theorem blueClosingArc_region (c : Configuration) {p : R3} (hp : p ∈ pathSet (blueClosingArc c)) :
    (p 1 = 5 ∧ p 2 = 0 ∧ -7 ≤ p 0 ∧ p 0 ≤ 7) ∨
    (p 0 = 7 ∧ p 2 = 0 ∧ lowerFrameY c - 3 ≤ p 1 ∧ p 1 ≤ 5) := by
  obtain ⟨hL, -, -, -, -⟩ := frame_heights c
  have hU : upperFrameY c ≤ 0 := by
    simp only [upperFrameY]
    have : (0 : ℝ) ≤ frameSize c := by positivity
    linarith
  obtain ⟨i, hi, u, hu, rfl⟩ := hp
  obtain ⟨hu0, hu1⟩ := hu
  have hi' : i < 2 := by simp [blueClosingArc] at hi; omega
  have hpos : 0 ≤ 5 - (lowerFrameY c - 3) := by linarith
  simp only [coord_lineMap]
  interval_cases i
  · left
    norm_num [blueClosingArc]
    and_intros <;> first | ring1 | nlinarith
  · right
    norm_num [blueClosingArc]
    and_intros <;> first
    | ring1
    | nlinarith [mul_nonneg hu0 hpos, mul_nonneg (sub_nonneg.mpr hu1) hpos]

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
