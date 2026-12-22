/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateGlobalSimplicity

/-!
# Uniform simplicity of closed loop-flipping templates

This file composes the six explicit source-shaped arcs into the closed polygon and proves that every
configuration gives an embedded `PLKnot`, uniformly over both sides, all integer twists, and both
crossing signs.
-/

@[expose] public section

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open TemplateGeometry MathlibExt.Topology.PolygonalArc

/-- Red-frame and left-column arcs glued at their common endpoint.

Source: derived here. -/
private noncomputable def path1 (c : Configuration) : List R3 :=
  redFrameArc c ++ (leftColumnArc c).tail

/-- `path1` with the upper-connector arc glued on.

Source: derived here. -/
private noncomputable def path2 (c : Configuration) : List R3 :=
  path1 c ++ (upperConnectorArc c).tail

/-- `path2` with the right-column arc glued on.

Source: derived here. -/
private noncomputable def path3 (c : Configuration) : List R3 :=
  path2 c ++ (rightColumnArc c).tail

/-- `path3` with the black-frame arc glued on.

Source: derived here. -/
private noncomputable def path4 (c : Configuration) : List R3 :=
  path3 c ++ (blackFrameArc c).tail

private theorem redFrameArc_length (c : Configuration) : (redFrameArc c).length = 6 := by
  simp [redFrameArc, redFrame]
private theorem leftColumnArc_length (c : Configuration) :
    (leftColumnArc c).length = 4 * boxSize c.red + 14 := by
  simp [leftColumnArc, leftColumn_length]
private theorem upperConnectorArc_length (c : Configuration) :
    (upperConnectorArc c).length = 3 := by
  simp [upperConnectorArc]
private theorem rightColumnArc_length (c : Configuration) :
    (rightColumnArc c).length = 4 * boxSize c.green + 14 := by
  simp [rightColumnArc, rightColumn_length]
private theorem blackFrameArc_length (c : Configuration) :
    (blackFrameArc c).length = 6 := by
  simp [blackFrameArc, blackFrame]
private theorem blueClosingArc_length (c : Configuration) :
    (blueClosingArc c).length = 3 := by
  simp [blueClosingArc]

private theorem path1_length (c : Configuration) : 2 ≤ (path1 c).length := by
  simp only [path1, List.length_append, List.length_tail]
  rw [redFrameArc_length, leftColumnArc_length]
  omega
private theorem path2_length (c : Configuration) : 2 ≤ (path2 c).length := by
  simp only [path2, List.length_append, List.length_tail]
  rw [upperConnectorArc_length]
  have := path1_length c
  omega
private theorem path3_length (c : Configuration) : 2 ≤ (path3 c).length := by
  simp only [path3, List.length_append, List.length_tail]
  rw [rightColumnArc_length]
  have := path2_length c
  omega
private theorem path4_length (c : Configuration) : 2 ≤ (path4 c).length := by
  simp only [path4, List.length_append, List.length_tail]
  rw [blackFrameArc_length]
  have := path3_length c
  omega

private theorem join12 (c : Configuration) :
    (redFrameArc c)[(redFrameArc c).length - 1]'(by simp [redFrameArc_length]) =
      (leftColumnArc c)[0]'(by simp [leftColumnArc_length]) := by
  have h2 : (leftColumnArc c)[0]'(by simp [leftColumnArc_length]) =
      (leftColumn c.red)[0]'(by simp [leftColumn_length]) :=
    List.getElem_append_left (by simp [leftColumn_length])
  rw [h2, leftColumn_getElem_zero]
  simp [redFrameArc, redFrame, redBottom]

private theorem join23 (c : Configuration) :
    (path1 c)[(path1 c).length - 1]'(by have := path1_length c; omega) =
      (upperConnectorArc c)[0]'(by simp [upperConnectorArc_length]) := by
  rw [show (path1 c)[(path1 c).length - 1]'(by have := path1_length c; omega) =
      (leftColumnArc c)[(leftColumnArc c).length - 1]'(by simp [leftColumnArc_length]) from
    by
      unfold path1
      rw [List.getElem_append_right (by simp [redFrameArc_length, leftColumnArc_length]),
        List.getElem_tail]
      exact getElem_congr_idx (by simp [redFrameArc_length, leftColumnArc_length])]
  simp [leftColumnArc, upperConnectorArc]

private theorem join34 (c : Configuration) :
    (path2 c)[(path2 c).length - 1]'(by have := path2_length c; omega) =
      (rightColumnArc c)[0]'(by simp [rightColumnArc_length]) := by
  rw [show (path2 c)[(path2 c).length - 1]'(by have := path2_length c; omega) =
      (upperConnectorArc c)[(upperConnectorArc c).length - 1]'
        (by simp [upperConnectorArc_length]) from
    by
      unfold path2
      rw [List.getElem_append_right
        (by have := path1_length c; simp [upperConnectorArc_length]),
        List.getElem_tail]
      exact getElem_congr_idx (by simp [upperConnectorArc_length])]
  have h4 : (rightColumnArc c)[0]'(by simp [rightColumnArc_length]) =
      (rightColumn c.green)[0]'(by simp [rightColumn_length]) :=
    List.getElem_append_left (by simp [rightColumn_length])
  rw [h4, rightColumn_getElem_zero]
  simp [upperConnectorArc, greenBottom]

private theorem join45 (c : Configuration) :
    (path3 c)[(path3 c).length - 1]'(by have := path3_length c; omega) =
      (blackFrameArc c)[0]'(by simp [blackFrameArc_length]) := by
  rw [show (path3 c)[(path3 c).length - 1]'(by have := path3_length c; omega) =
      (rightColumnArc c)[(rightColumnArc c).length - 1]'(by simp [rightColumnArc_length]) from
    by
      unfold path3
      rw [List.getElem_append_right
        (by have := path2_length c; simp [rightColumnArc_length]),
        List.getElem_tail]
      exact getElem_congr_idx (by simp [rightColumnArc_length])]
  simp [rightColumnArc, blackFrameArc, blackFrame]

private theorem join56 (c : Configuration) :
    (path4 c)[(path4 c).length - 1]'(by have := path4_length c; omega) =
      (blueClosingArc c)[0]'(by simp [blueClosingArc_length]) := by
  rw [show (path4 c)[(path4 c).length - 1]'(by have := path4_length c; omega) =
      (blackFrameArc c)[(blackFrameArc c).length - 1]'(by simp [blackFrameArc_length]) from
    by
      unfold path4
      rw [List.getElem_append_right
        (by have := path3_length c; simp [blackFrameArc_length]),
        List.getElem_tail]
      exact getElem_congr_idx (by simp [blackFrameArc_length])]
  simp [blackFrameArc, blueClosingArc]

private theorem path4_getElem_zero (c : Configuration) :
    (path4 c)[0]'(by have := path4_length c; omega) =
      BraidClosure.mkR3 7 (lowerFrameY c - 3) 0 := by
  simp [path4, path3, path2, path1, redFrameArc, redFrame]

private theorem join61 (c : Configuration) :
    (blueClosingArc c)[(blueClosingArc c).length - 1]'(by simp [blueClosingArc_length]) =
      (path4 c)[0]'(by have := path4_length c; omega) := by
  rw [path4_getElem_zero]
  simp [blueClosingArc]

private theorem mem_path1 {c : Configuration} {p : R3} (hp : p ∈ pathSet (path1 c)) :
    p ∈ pathSet (redFrameArc c) ∨ p ∈ pathSet (leftColumnArc c) :=
  pathSet_append_tail (by simp [redFrameArc_length]) (by simp [leftColumnArc_length]) (join12 c) hp

private theorem mem_path2 {c : Configuration} {p : R3} (hp : p ∈ pathSet (path2 c)) :
    p ∈ pathSet (redFrameArc c) ∨ p ∈ pathSet (leftColumnArc c) ∨
      p ∈ pathSet (upperConnectorArc c) := by
  rcases pathSet_append_tail (by have := path1_length c; omega) (by simp [upperConnectorArc_length])
    (join23 c) hp with h | h
  · rcases mem_path1 h with h | h <;> simp [h]
  · simp [h]

private theorem mem_path3 {c : Configuration} {p : R3} (hp : p ∈ pathSet (path3 c)) :
    p ∈ pathSet (redFrameArc c) ∨ p ∈ pathSet (leftColumnArc c) ∨
      p ∈ pathSet (upperConnectorArc c) ∨
      p ∈ pathSet (rightColumnArc c) := by
  rcases pathSet_append_tail (by have := path2_length c; omega) (by simp [rightColumnArc_length])
    (join34 c) hp with h | h
  · rcases mem_path2 h with h | h | h <;> simp [h]
  · simp [h]

private theorem mem_path4 {c : Configuration} {p : R3} (hp : p ∈ pathSet (path4 c)) :
    p ∈ pathSet (redFrameArc c) ∨ p ∈ pathSet (leftColumnArc c) ∨
      p ∈ pathSet (upperConnectorArc c) ∨
      p ∈ pathSet (rightColumnArc c) ∨ p ∈ pathSet (blackFrameArc c) := by
  rcases pathSet_append_tail (by have := path3_length c; omega) (by simp [blackFrameArc_length])
    (join45 c) hp with h | h
  · rcases mem_path3 h with h | h | h | h <;> simp [h]
  · simp [h]

private theorem upperFrameY_nonpos (c : Configuration) : upperFrameY c ≤ 0 := by
  simp only [upperFrameY]
  have : (0 : ℝ) ≤ frameSize c := by positivity
  linarith

private theorem meetA (c : Configuration) {p : R3} (h1 : p ∈ pathSet (redFrameArc c))
    (h2 : p ∈ pathSet (leftColumnArc c)) :
    p = (leftColumnArc c)[0]'(by simp [leftColumnArc_length]) := by
  rw [← join12]
  have hv : (redFrameArc c)[(redFrameArc c).length - 1]'(by simp [redFrameArc_length]) =
      BraidClosure.mkR3 (-3) (redBottom c) 0 := by simp [redFrameArc, redFrame]
  rw [hv]
  obtain ⟨hL, hr, hr1, hg, hg1⟩ := frame_heights c
  rcases leftColumnArc_region c h2 with ⟨a1, a2, a3, a4, a5, -⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases redFrameArc_region c h1 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
      ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
    first
    | (exfalso; linarith)
    | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith)

private theorem meetB (c : Configuration) {p : R3} (hP : p ∈ pathSet (path1 c))
    (h3 : p ∈ pathSet (upperConnectorArc c)) :
    p = (upperConnectorArc c)[0]'(by simp [upperConnectorArc_length]) := by
  have hv : (upperConnectorArc c)[0]'(by simp [upperConnectorArc_length]) =
      BraidClosure.mkR3 (-1) (upperFrameY c) 0 := by simp [upperConnectorArc]
  rw [hv]
  obtain ⟨hL, hr, hr1, hg, hg1⟩ := frame_heights c
  rcases upperConnectorArc_region c h3 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases mem_path1 hP with h | h
  all_goals first
    | (rcases redFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
        ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
      (exfalso; linarith))
    | (rcases leftColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;>
      first
      | (exfalso; linarith)
      | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith))

private theorem meetC (c : Configuration) {p : R3} (hP : p ∈ pathSet (path2 c))
    (h4 : p ∈ pathSet (rightColumnArc c)) :
    p = (rightColumnArc c)[0]'(by simp [rightColumnArc_length]) := by
  rw [← join34]
  have hv : (path2 c)[(path2 c).length - 1]'(by have := path2_length c; omega) =
      BraidClosure.mkR3 1 (greenBottom c) 0 := by
    rw [join34]
    have h4 : (rightColumnArc c)[0]'(by simp [rightColumnArc_length]) =
        (rightColumn c.green)[0]'(by simp [rightColumn_length]) :=
      List.getElem_append_left (by simp [rightColumn_length])
    rw [h4, rightColumn_getElem_zero]
    rfl
  rw [hv]
  obtain ⟨hL, hr, hr1, hg, hg1⟩ := frame_heights c
  rcases rightColumnArc_region c h4 with ⟨a1, a2, a3, a4, a5, -⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases mem_path2 hP with h | h | h
  all_goals first
    | (rcases redFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
        ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
      (exfalso; linarith))
    | (rcases leftColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;>
      (exfalso; linarith))
    | (rcases upperConnectorArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
      first
      | (exfalso; linarith)
      | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith))

private theorem meetD (c : Configuration) {p : R3} (hP : p ∈ pathSet (path3 c))
    (h5 : p ∈ pathSet (blackFrameArc c)) :
    p = (blackFrameArc c)[0]'(by simp [blackFrameArc_length]) := by
  have hv : (blackFrameArc c)[0]'(by simp [blackFrameArc_length]) =
      BraidClosure.mkR3 3 (lowerFrameY c) 0 := by simp [blackFrameArc, blackFrame]
  rw [hv]
  obtain ⟨hL, hr, hr1, hg, hg1⟩ := frame_heights c
  have hU := upperFrameY_nonpos c
  have he := crossingDepth_cases c.crossing
  rcases mem_path3 hP with h | h | h | h
  · exfalso
    rcases blackFrameArc_region c h5 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
        ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases redFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
        ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
      first
      | linarith
      | (rcases he with he | he <;> rw [he] at a2 b2 <;> linarith)
  · exfalso
    rcases blackFrameArc_region c h5 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
        ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases leftColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;> linarith
  · exfalso
    rcases blackFrameArc_region c h5 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
        ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases upperConnectorArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;> linarith
  · rcases blackFrameArc_region c h5 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ |
        ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases rightColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;>
      first
      | (exfalso; linarith)
      | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith)

private theorem meetE (c : Configuration) {p : R3} (hP : p ∈ pathSet (path4 c))
    (h6 : p ∈ pathSet (blueClosingArc c)) :
    p = (path4 c)[0]'(by have := path4_length c; omega) ∨
      p = (blueClosingArc c)[0]'(by simp [blueClosingArc_length]) := by
  have hv : (blueClosingArc c)[0]'(by simp [blueClosingArc_length]) =
      BraidClosure.mkR3 (-7) 5 0 := by
    simp [blueClosingArc]
  rw [hv, path4_getElem_zero]
  obtain ⟨hL, hr, hr1, hg, hg1⟩ := frame_heights c
  have hU := upperFrameY_nonpos c
  rcases blueClosingArc_region c h6 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · right
    rcases mem_path4 hP with h | h | h | h | h
    · rcases redFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
        ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;> (exfalso; linarith)
    · rcases leftColumnArc_region c h with ⟨-, -, -, -, -, five⟩ | ⟨b1, b2, b3, b4⟩
      · exact absurd a2 (five a1)
      · exfalso; linarith
    · rcases upperConnectorArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        (exfalso; linarith)
    · rcases rightColumnArc_region c h with ⟨-, -, -, -, -, five⟩ | ⟨b1, b2, b3, b4⟩
      · exact absurd a2 (five a1)
      · exfalso; linarith
    · rcases blackFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        first
        | (exfalso; linarith)
        | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith)
  · left
    rcases mem_path4 hP with h | h | h | h | h
    · rcases redFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        first
        | (exfalso; linarith)
        | exact eq_mkR3_of_coords (by linarith) (by linarith) (by linarith)
    · rcases leftColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;>
        (exfalso; linarith)
    · rcases upperConnectorArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;>
        (exfalso; linarith)
    · rcases rightColumnArc_region c h with ⟨b1, b2, b3, b4, b5, -⟩ | ⟨b1, b2, b3, b4⟩ <;>
        (exfalso; linarith)
    · rcases blackFrameArc_region c h with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ |
          ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩ <;> (exfalso; linarith)

private theorem path4_isArc (c : Configuration) : IsArc (path4 c) := by
  have h1 : IsArc (path1 c) :=
    (redFrameArc_isArc c).append_tail (leftColumnArc_isArc c)
      (by simp [redFrameArc_length]) (by simp [leftColumnArc_length])
      (join12 c) (fun _ hp hq => meetA c hp hq)
  have h2 : IsArc (path2 c) :=
    h1.append_tail (upperConnectorArc_isArc c) (path1_length c)
      (by simp [upperConnectorArc_length]) (join23 c)
      (fun _ hp hq => meetB c hp hq)
  have h3 : IsArc (path3 c) :=
    h2.append_tail (rightColumnArc_isArc c) (path2_length c)
      (by simp [rightColumnArc_length]) (join34 c)
      (fun _ hp hq => meetC c hp hq)
  exact h3.append_tail (blackFrameArc_isArc c) (path3_length c)
    (by simp [blackFrameArc_length]) (join45 c)
    (fun _ hp hq => meetD c hp hq)

private theorem halfOpen_of_list_eq {L L' : List R3} (h : L = L')
    (hL' : ∀ {i j : ℕ} (hi : i + 1 < L'.length) (hj : j + 1 < L'.length) {u v : ℝ},
      u ∈ Set.Ico (0 : ℝ) 1 → v ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap (L'[i]'(by omega)) L'[i + 1] u =
        AffineMap.lineMap (L'[j]'(by omega)) L'[j + 1] v → i = j ∧ u = v) :
    ∀ {i j : ℕ} (hi : i + 1 < L.length) (hj : j + 1 < L.length) {u v : ℝ},
      u ∈ Set.Ico (0 : ℝ) 1 → v ∈ Set.Ico (0 : ℝ) 1 →
      AffineMap.lineMap (L[i]'(by omega)) L[i + 1] u =
        AffineMap.lineMap (L[j]'(by omega)) L[j + 1] v → i = j ∧ u = v := by
  subst h
  exact hL'

/-- Every explicit source-shaped closed template is an embedded polygonal knot.

Source: derived here. -/
theorem closedTemplate_isSimple (c : Configuration) : (closedTemplate c).IsSimple := by
  have hclosed :
      closedTemplateVertices c ++
          [(closedTemplateVertices c)[0]'(by simp [closedTemplateVertices, redFrame])] =
        path4 c ++ (blueClosingArc c).tail := by
    have hzero :
        (closedTemplateVertices c)[0]'(by simp [closedTemplateVertices, redFrame]) =
          BraidClosure.mkR3 7 (lowerFrameY c - 3) 0 := by
      simp [closedTemplateVertices, redFrame]
    rw [hzero]
    obtain ⟨as, hLc⟩ : ∃ as, leftColumn c.red =
        BraidClosure.mkR3 (-3) (redBottom c) 0 :: as := by
      have h0 := leftColumn_getElem_zero c.red
      have hl := leftColumn_length c.red
      cases h : leftColumn c.red with
      | nil => rw [h] at hl; simp at hl
      | cons a as =>
          refine ⟨as, ?_⟩
          simp only [h, List.getElem_cons_zero] at h0
          rw [h0]
          rfl
    obtain ⟨gs, hRc⟩ : ∃ gs, rightColumn c.green =
        BraidClosure.mkR3 1 (greenBottom c) 0 :: gs := by
      have h0 := rightColumn_getElem_zero c.green
      have hl := rightColumn_length c.green
      cases h : rightColumn c.green with
      | nil => rw [h] at hl; simp at hl
      | cons a gs =>
          refine ⟨gs, ?_⟩
          simp only [h, List.getElem_cons_zero] at h0
          rw [h0]
          rfl
    simp only [closedTemplateVertices, path4, path3, path2, path1, redFrameArc,
      leftColumnArc, upperConnectorArc, rightColumnArc, blackFrameArc, blueClosingArc, hLc,
      hRc, redFrame, blackFrame, blueFrame]
    simp
  apply isSimple_of_closedPath
  intro i j hi hj u v hu hv heq
  exact halfOpen_of_list_eq hclosed
    (fun {_ _} hi hj {_ _} hu hv heq =>
      halfOpen_append_tail_of_arcs (path4_isArc c) (blueClosingArc_isArc c) (path4_length c)
        (by simp [blueClosingArc_length]) (join56 c) (join61 c) (fun _ hp hq => meetE c hp hq)
        hi hj hu hv heq)
    hi hj hu hv heq

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
