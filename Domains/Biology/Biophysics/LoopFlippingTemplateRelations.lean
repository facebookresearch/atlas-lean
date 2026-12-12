/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateMoves

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Reflection and loop exchange for polygonal loop-flipping templates

This file realizes the remaining geometric symmetries of the explicit source-shaped family.
Reflection is an exact vertex identity. Loop exchange is a position-dependent positive depth
rescaling followed by the Figure S23 half-turn.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open TemplateGeometry

/-- Reflection reverses the sign of every source twist box.

Source: derived here. -/
@[simp] theorem boxPositive_reflect (l : Loop) :
    boxPositive l.reflect = !(boxPositive l) := by
  obtain ⟨s, a⟩ := l
  cases s
  · change decide (1 ≤ -a + 1) = !(decide (1 ≤ a))
    by_cases h : 1 ≤ a
    · have hz : ¬1 ≤ -a + 1 := by omega
      simp [h, hz]
    · have hz : 1 ≤ -a + 1 := by omega
      simp [h, hz]
  · change decide (1 ≤ -a) = !(decide (1 ≤ a + 1))
    by_cases h : 1 ≤ a + 1
    · have hz : ¬1 ≤ -a := by omega
      simp [h, hz]
    · have hz : 1 ≤ -a := by omega
      simp [h, hz]

/-- Reflection preserves whether the separate Figure S24 zone contains a crossing.

Source: derived here. -/
@[simp] theorem zoneCrosses_reflect (l : Loop) : zoneCrosses l.reflect = zoneCrosses l := by
  obtain ⟨s, a⟩ := l
  cases s
  · have hb := boxPositive_reflect ⟨.R, a⟩
    simp only [Loop.reflect] at hb
    simp only [Loop.reflect, zoneCrosses]
    rw [hb]
    simp
  · have hb := boxPositive_reflect ⟨.L, a⟩
    simp only [Loop.reflect] at hb
    simpa only [Loop.reflect, zoneCrosses] using hb

/-- Reflection preserves the total number of lane changes.

Source: derived here. -/
@[simp] theorem topStep_reflect (l : Loop) : topStep l.reflect = topStep l := by
  simp [topStep]

/-- Reflection negates the depth of every tracked strand.

Source: derived here. -/
@[simp] theorem strandDepth_reflect (l : Loop) (opposite : Bool) (k : ℕ) :
    strandDepth l.reflect opposite k = -strandDepth l opposite k := by
  simp only [strandDepth, boxPositive_reflect]
  split <;> split <;> split <;> simp_all

@[simp] theorem reflectDepth_mkR3 (x y z : ℝ) :
    reflectDepth (BraidClosure.mkR3 x y z) = BraidClosure.mkR3 x y (-z) := by
  ext i
  fin_cases i <;> simp [reflectDepth, BraidClosure.mkR3, PiLp.toLp_apply]

@[simp] theorem reflectDepth_strandBottom (l : Loop) (opposite : Bool) :
    reflectDepth (strandBottom l opposite) = strandBottom l.reflect opposite := by
  simp [strandBottom]

@[simp] theorem reflectDepth_strandRamp (l : Loop) (opposite : Bool) :
    reflectDepth (strandRamp l opposite) = strandRamp l.reflect opposite := by
  simp [strandRamp]

@[simp] theorem reflectDepth_cellCross (l : Loop) (opposite : Bool) (k : ℕ) :
    reflectDepth (cellCross l opposite k) = cellCross l.reflect opposite k := by
  simp [cellCross]

@[simp] theorem reflectDepth_cellSwap (l : Loop) (opposite : Bool) (k : ℕ) :
    reflectDepth (cellSwap l opposite k) = cellSwap l.reflect opposite k := by
  simp [cellSwap]

@[simp] theorem reflectDepth_zoneTop (l : Loop) (opposite : Bool) :
    reflectDepth (zoneTop l opposite) = zoneTop l.reflect opposite := by
  simp [zoneTop]

@[simp] theorem reflectDepth_legTop (l : Loop) (opposite : Bool) :
    reflectDepth (legTop l opposite) = legTop l.reflect opposite := by
  simp [legTop]

/-- Reflection acts pointwise on each lower twist-box path.

Source: derived here. -/
theorem reflectDepth_columnCore (l : Loop) (opposite : Bool) :
    (columnCore l opposite).map reflectDepth = columnCore l.reflect opposite := by
  simp [columnCore, List.map_flatMap]

/-- Reflection acts pointwise on each complete tracked strand.

Source: derived here. -/
theorem reflectDepth_columnStrand (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).map reflectDepth = columnStrand l.reflect opposite := by
  simp [columnStrand, reflectDepth_columnCore]

/-- Reflection changes the canonical right cap into the reversed canonical left cap.

Source: derived here. -/
theorem reflectDepth_rightCap : rightCap.map reflectDepth = leftCap.reverse := by
  norm_num [rightCap, leftCap, hookTurn, TopAmbientIsotopy.horizontalShear,
    horizontalShearMap, hookDisplacement, hookBeta, hookSigma, clamp,
    BraidClosure.mkR3, reflectDepth, PiLp.toLp_apply]

/-- Reflection changes the canonical left cap into the reversed canonical right cap.

Source: derived here. -/
theorem reflectDepth_leftCap : leftCap.map reflectDepth = rightCap.reverse := by
  norm_num [rightCap, leftCap, hookTurn, TopAmbientIsotopy.horizontalShear,
    horizontalShearMap, hookDisplacement, hookBeta, hookSigma, clamp,
    BraidClosure.mkR3, reflectDepth, PiLp.toLp_apply]
  repeat' apply And.intro
  all_goals ext i
  all_goals fin_cases i <;> norm_num

private theorem decide_mod_two_one_eq_not_zero (n : ℕ) :
    decide (n % 2 = 1) = !(decide (n % 2 = 0)) := by
  by_cases hzero : n % 2 = 0
  · simp [hzero]
  · have hlt := Nat.mod_lt n (by decide : 0 < 2)
    have hone : n % 2 = 1 := by omega
    simp [hone]

private theorem decide_mod_two_zero_eq_not_one (n : ℕ) :
    decide (n % 2 = 0) = !(decide (n % 2 = 1)) := by
  rw [decide_mod_two_one_eq_not_zero]
  simp

/-- Reflection reverses the selected traversal direction of the canonical cap.

Source: derived here. -/
@[simp] theorem capForward_reflect (l : Loop) : capForward l.reflect = !(capForward l) := by
  obtain ⟨s, a⟩ := l
  cases s
  · change decide (topStep (Loop.reflect ⟨.R, a⟩) % 2 = 1) =
      !(decide (topStep ⟨.R, a⟩ % 2 = 0))
    rw [topStep_reflect]
    exact decide_mod_two_one_eq_not_zero _
  · change decide (topStep (Loop.reflect ⟨.L, a⟩) % 2 = 0) =
      !(decide (topStep ⟨.L, a⟩ % 2 = 1))
    rw [topStep_reflect]
    exact decide_mod_two_zero_eq_not_one _

/-- Reflection acts pointwise on the cap after its source traversal direction is selected.

Source: derived here. -/
theorem reflectDepth_orientedCap (l : Loop) :
    (orientedCap l).map reflectDepth = orientedCap l.reflect := by
  obtain ⟨s, a⟩ := l
  cases s
  · have hreflect := capForward_reflect ⟨.R, a⟩
    simp only [Loop.reflect] at hreflect
    cases h : capForward ⟨.R, a⟩ <;>
      simp [orientedCap, h, hreflect, loopCap, Loop.reflect,
        List.map_reverse, reflectDepth_rightCap]
  · have hreflect := capForward_reflect ⟨.L, a⟩
    simp only [Loop.reflect] at hreflect
    cases h : capForward ⟨.L, a⟩ <;>
      simp [orientedCap, h, hreflect, loopCap, Loop.reflect,
        List.map_reverse, reflectDepth_leftCap]

/-- Reflection acts pointwise on a complete right-column loop template.

Source: derived here. -/
theorem reflectDepth_rightColumn (l : Loop) :
    (rightColumn l).map reflectDepth = rightColumn l.reflect := by
  simp [rightColumn, List.map_append, List.map_tail, List.map_reverse,
    reflectDepth_columnStrand, reflectDepth_orientedCap]

@[simp] theorem reflectDepth_halfTurn_scaleDepth (s : ℝ) (p : R3) :
    reflectDepth (halfTurn (scaleDepth s p)) =
      halfTurn (scaleDepth s (reflectDepth p)) := by
  ext i
  fin_cases i <;>
    simp [reflectDepth, halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Reflection acts pointwise on a complete shallow left-column loop template.

Source: derived here. -/
theorem reflectDepth_leftColumn (l : Loop) :
    (leftColumn l).map reflectDepth = leftColumn l.reflect := by
  simp only [leftColumn, List.map_reverse, List.map_map]
  congr 1
  rw [show reflectDepth ∘ (halfTurn ∘ scaleDepth (1 / 3)) =
      (halfTurn ∘ scaleDepth (1 / 3)) ∘ reflectDepth by
    funext p
    exact reflectDepth_halfTurn_scaleDepth (1 / 3) p]
  rw [← List.map_map, reflectDepth_rightColumn]

@[simp] theorem crossingDepth_flip (e : Crossing) :
    crossingDepth e.flip = -crossingDepth e := by
  cases e <;> norm_num [Crossing.flip, crossingDepth]

@[simp] theorem frameSize_mirror (c : Configuration) : frameSize c.mirror = frameSize c := by
  simp [frameSize, Configuration.mirror]

@[simp] theorem upperFrameY_mirror (c : Configuration) :
    upperFrameY c.mirror = upperFrameY c := by
  simp [upperFrameY]

@[simp] theorem lowerFrameY_mirror (c : Configuration) :
    lowerFrameY c.mirror = lowerFrameY c := by
  simp [lowerFrameY]

/-- Reflection acts pointwise on the red lower frame.

Source: derived here. -/
theorem reflectDepth_redFrame (c : Configuration) :
    (redFrame c).map reflectDepth = redFrame c.mirror := by
  simp only [redFrame, List.map_cons, List.map_nil]
  rw [lowerFrameY_mirror]
  simp [Configuration.mirror]

/-- Reflection acts pointwise on the black lower frame.

Source: derived here. -/
theorem reflectDepth_blackFrame (c : Configuration) :
    (blackFrame c).map reflectDepth = blackFrame c.mirror := by
  simp only [blackFrame, List.map_cons, List.map_nil]
  rw [lowerFrameY_mirror]
  simp [Configuration.mirror]

/-- Reflection fixes the planar blue closing frame pointwise.

Source: derived here. -/
theorem reflectDepth_blueFrame : blueFrame.map reflectDepth = blueFrame := by
  simp [blueFrame]

/-- Reflection of the projection plane is an exact vertex-list identity for the uniform family.

Source: derived here. -/
theorem reflectDepth_closedTemplateVertices (c : Configuration) :
    (closedTemplateVertices c).map reflectDepth = closedTemplateVertices c.mirror := by
  simp only [closedTemplateVertices, List.map_append, List.map_cons, List.map_nil]
  rw [reflectDepth_redFrame, reflectDepth_leftColumn, reflectDepth_rightColumn,
    reflectDepth_blackFrame, reflectDepth_blueFrame, upperFrameY_mirror]
  simp [Configuration.mirror]

/-- Reflection is affine on every Euclidean line segment.

Source: derived here. -/
theorem reflectDepth_lineMap (p q : R3) (u : ℝ) :
    reflectDepth (AffineMap.lineMap p q u) =
      AffineMap.lineMap (reflectDepth p) (reflectDepth q) u := by
  ext i
  fin_cases i <;>
    simp [reflectDepth, AffineMap.lineMap_apply_module, PiLp.toLp_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Reflection commutes with every polygonal parametrization in the uniform family.

Source: derived here. -/
theorem reflectDepth_closedTemplate_plCurve (c : Configuration) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c).length : ℝ)) :
    reflectDepth (plCurve (closedTemplateVertices c) t) =
      plCurve (closedTemplateVertices c.mirror) t := by
  let source := closedTemplateVertices c
  have hmap : source.map reflectDepth = closedTemplateVertices c.mirror := by
    simpa [source] using reflectDepth_closedTemplateVertices c
  change reflectDepth (plCurve source t) = plCurve (closedTemplateVertices c.mirror) t
  rw [← hmap]
  have hlen : (source.map reflectDepth).length = source.length := by simp
  apply plCurve_map_of_edges source (source.map reflectDepth) reflectDepth hlen
  · intro i u hu
    have hget (j : Fin source.length) :
        (source.map reflectDepth).get (Fin.cast hlen.symm j) = reflectDepth (source.get j) := by
      simp
    have hnext : nextIndex (source.map reflectDepth) (Fin.cast hlen.symm i) =
        Fin.cast hlen.symm (nextIndex source i) := by
      apply Fin.ext
      simp [nextIndex]
    rw [hget i, hnext, hget (nextIndex source i)]
    exact reflectDepth_lineMap _ _ _
  · exact ht

/-- Reflection of the projection plane carries each template image exactly to its mirror image.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, main text §4,
Lemma 1, and SI Appendix §3, Proposition 1(3). The exact polygonal-image identity is derived
here. -/
theorem reflectDepth_closedTemplate_image (c : Configuration) :
    reflectDepth '' (closedTemplate c).image = (closedTemplate c.mirror).image := by
  have hlen : (closedTemplateVertices c.mirror).length =
      (closedTemplateVertices c).length := by
    rw [← reflectDepth_closedTemplateVertices c, List.length_map]
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htSource : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c).length : ℝ) := by
      simpa [closedTemplate] using ht
    have htTarget : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c.mirror).length : ℝ) := by
      simpa [hlen] using htSource
    refine ⟨t, by simpa [closedTemplate] using htTarget, ?_⟩
    change plCurve (closedTemplateVertices c.mirror) t =
      reflectDepth (plCurve (closedTemplateVertices c) t)
    exact (reflectDepth_closedTemplate_plCurve c htSource).symm
  · rintro ⟨t, ht, rfl⟩
    have htTarget : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c.mirror).length : ℝ) := by
      simpa [closedTemplate] using ht
    have htSource : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c).length : ℝ) := by
      simpa [hlen] using htTarget
    refine ⟨plCurve (closedTemplateVertices c) t,
      ⟨t, by simpa [closedTemplate] using htSource, rfl⟩, ?_⟩
    exact reflectDepth_closedTemplate_plCurve c htSource

/-- Logarithmic depth factor used before the Figure S23 half-turn. It is zero on the lower frame,
`log 3` on the shallow left column, and `-log 3` on the deep right column.

Source: derived here. -/
noncomputable def exchangeLog (c : Configuration) (q : ℝ × ℝ) : ℝ :=
  -Real.log 3 * clamp (-1) 1 q.1 * clamp 0 1 (q.2 - upperFrameY c)

/-- The Figure S23 logarithmic depth factor is continuous.

Source: derived here. -/
theorem continuous_exchangeLog (c : Configuration) : Continuous (exchangeLog c) := by
  unfold exchangeLog clamp
  fun_prop

/-- Figure S23 first rescales depth by position and then rotates by a half-turn.

Source: derived here. -/
noncomputable def exchangeTurn (c : Configuration) : TopAmbientIsotopy :=
  (TopAmbientIsotopy.depthScale (exchangeLog c) (continuous_exchangeLog c)).comp
    (TopAmbientIsotopy.verticalRotation 0)

/-- On the right upper column, the Figure S23 logarithmic factor is `-log 3`.

Source: derived here. -/
theorem exchangeLog_of_right {c : Configuration} {p : R3}
    (hx : 1 ≤ p 0) (hy : upperFrameY c + 1 ≤ p 1) :
    exchangeLog c (p 0, p 1) = -Real.log 3 := by
  unfold exchangeLog clamp
  rw [min_eq_left hx, max_eq_right (by norm_num),
    min_eq_left (by linarith), max_eq_right (by norm_num)]
  ring

/-- On the left upper column, the Figure S23 logarithmic factor is `log 3`.

Source: derived here. -/
theorem exchangeLog_of_left {c : Configuration} {p : R3}
    (hx : p 0 ≤ -1) (hy : upperFrameY c + 1 ≤ p 1) :
    exchangeLog c (p 0, p 1) = Real.log 3 := by
  unfold exchangeLog clamp
  rw [min_eq_right (by linarith), max_eq_left hx,
    min_eq_left (by linarith), max_eq_right (by norm_num)]
  ring

/-- On and below the upper connector, the Figure S23 logarithmic factor vanishes.

Source: derived here. -/
theorem exchangeLog_of_lower {c : Configuration} {p : R3}
    (hy : p 1 ≤ upperFrameY c) : exchangeLog c (p 0, p 1) = 0 := by
  have hclamp : clamp 0 1 (p 1 - upperFrameY c) = 0 := by
    unfold clamp
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [exchangeLog, hclamp]
  ring

/-- At time one, the Figure S23 depth scaling divides right-column depth by three.

Source: derived here. -/
theorem depthScaleMap_exchange_right {c : Configuration} {p : R3}
    (hx : 1 ≤ p 0) (hy : upperFrameY c + 1 ≤ p 1) :
    depthScaleMap (exchangeLog c) 1 p = scaleDepth (1 / 3) p := by
  have hlog := exchangeLog_of_right hx hy
  ext i
  fin_cases i
  · simp [depthScaleMap, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp [depthScaleMap, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp [depthScaleMap, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply, hlog,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- At time one, the Figure S23 depth scaling triples left-column depth.

Source: derived here. -/
theorem depthScaleMap_exchange_left {c : Configuration} {p : R3}
    (hx : p 0 ≤ -1) (hy : upperFrameY c + 1 ≤ p 1) :
    depthScaleMap (exchangeLog c) 1 p = scaleDepth 3 p := by
  have hlog := exchangeLog_of_left hx hy
  ext i
  fin_cases i <;>
    simp [depthScaleMap, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply, hlog,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- At time one, the Figure S23 depth scaling fixes the lower frame.

Source: derived here. -/
theorem depthScaleMap_exchange_lower {c : Configuration} {p : R3}
    (hy : p 1 ≤ upperFrameY c) : depthScaleMap (exchangeLog c) 1 p = p := by
  have hlog := exchangeLog_of_lower hy
  ext i
  fin_cases i <;> simp [depthScaleMap, PiLp.toLp_apply, hlog]

/-- The endpoint of the Figure S23 isotopy is depth scaling followed by the exact half-turn.

Source: derived here. -/
theorem exchangeTurn_apply (c : Configuration) (p : R3) :
    (exchangeTurn c).H 1 p = halfTurn (depthScaleMap (exchangeLog c) 1 p) := by
  change verticalRotationMap 0 1 (depthScaleMap (exchangeLog c) 1 p) = _
  rw [verticalRotationMap_one]
  ext i
  fin_cases i <;> simp [halfTurn, BraidClosure.mkR3, PiLp.toLp_apply]

@[simp] theorem one_le_rightLane (opposite : Bool) : 1 ≤ rightLane opposite := by
  cases opposite <;> norm_num [rightLane]

@[simp] theorem one_le_strandLane (opposite : Bool) (k : ℕ) :
    1 ≤ strandLane opposite k := by
  unfold strandLane
  split <;> exact one_le_rightLane _

/-- Every vertex of a right-column loop template lies in the right half-space `x ≥ 1`.

Source: derived here. -/
theorem rightColumn_x_lower {l : Loop} {p : R3} (hp : p ∈ rightColumn l) : 1 ≤ p 0 := by
  have core {opposite : Bool} {q : R3} (hq : q ∈ columnCore l opposite) : 1 ≤ q 0 := by
    simp only [columnCore, List.mem_append, List.mem_flatMap, List.mem_range] at hq
    rcases hq with hq | ⟨k, hk, hq⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
      · simp [strandRamp, BraidClosure.mkR3, PiLp.toLp_apply]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        simp [cellCross, cellSwap, BraidClosure.mkR3, PiLp.toLp_apply]
  have strand {opposite : Bool} {q : R3} (hq : q ∈ columnStrand l opposite) : 1 ≤ q 0 := by
    simp only [columnStrand, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact core hq
    · simp [zoneTop, BraidClosure.mkR3, PiLp.toLp_apply]
    · simp [legTop, BraidClosure.mkR3, PiLp.toLp_apply]
  have rightCapX {q : R3} (hq : q ∈ rightCap) : 1 ≤ q 0 := by
    simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
  have leftCapX {q : R3} (hq : q ∈ leftCap) : 1 ≤ q 0 := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
        hookDisplacement, hookBeta, hookSigma, clamp, BraidClosure.mkR3,
        PiLp.toLp_apply]
  simp only [rightColumn, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact strand hp
  · have hp' := List.mem_of_mem_tail hp
    simp only [orientedCap, loopCap] at hp'
    obtain ⟨s, a⟩ := l
    cases s <;> split at hp'
    · exact rightCapX hp'
    · exact rightCapX (List.mem_reverse.mp hp')
    · exact leftCapX hp'
    · exact leftCapX (List.mem_reverse.mp hp')
  · exact strand (List.mem_reverse.mp (List.mem_of_mem_tail hp))

/-- Every vertex of a right-column loop template lies above its bottom frame endpoint.

Source: derived here. -/
theorem rightColumn_y_lower {l : Loop} {p : R3} (hp : p ∈ rightColumn l) :
    1 - 2 * (boxSize l : ℝ) ≤ p 1 := by
  have hm : (0 : ℝ) ≤ boxSize l := by positivity
  have core {opposite : Bool} {q : R3} (hq : q ∈ columnCore l opposite) :
      1 - 2 * (boxSize l : ℝ) ≤ q 1 := by
    simp only [columnCore, List.mem_append, List.mem_flatMap, List.mem_range] at hq
    rcases hq with hq | ⟨k, hk, hq⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
      · simp [strandRamp, BraidClosure.mkR3, PiLp.toLp_apply]
    · have hk0 : (0 : ℝ) ≤ k := by positivity
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp [cellCross, BraidClosure.mkR3, PiLp.toLp_apply]
        linarith
      · simp [cellSwap, BraidClosure.mkR3, PiLp.toLp_apply]
        linarith
  have strand {opposite : Bool} {q : R3} (hq : q ∈ columnStrand l opposite) :
      1 - 2 * (boxSize l : ℝ) ≤ q 1 := by
    simp only [columnStrand, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact core hq
    · simp [zoneTop, BraidClosure.mkR3, PiLp.toLp_apply]
      linarith
    · simp [legTop, BraidClosure.mkR3, PiLp.toLp_apply]
      linarith
  have rightCapY {q : R3} (hq : q ∈ rightCap) :
      1 - 2 * (boxSize l : ℝ) ≤ q 1 := by
    simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [BraidClosure.mkR3, PiLp.toLp_apply] <;> linarith
  have leftCapY {q : R3} (hq : q ∈ leftCap) :
      1 - 2 * (boxSize l : ℝ) ≤ q 1 := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have := rightCapY hr
    simpa [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      BraidClosure.mkR3, PiLp.toLp_apply] using this
  simp only [rightColumn, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact strand hp
  · have hp' := List.mem_of_mem_tail hp
    simp only [orientedCap, loopCap] at hp'
    obtain ⟨s, a⟩ := l
    cases s <;> split at hp'
    · exact rightCapY hp'
    · exact rightCapY (List.mem_reverse.mp hp')
    · exact leftCapY hp'
    · exact leftCapY (List.mem_reverse.mp hp')
  · exact strand (List.mem_reverse.mp (List.mem_of_mem_tail hp))

/-- A right column whose box fits the common frame lies above the S23 cutoff band.

Source: derived here. -/
theorem rightColumn_above_exchangeCutoff (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) {p : R3} (hp : p ∈ rightColumn l) :
    upperFrameY c + 1 ≤ p 1 := by
  have hp' := rightColumn_y_lower hp
  have hsize' : (boxSize l : ℝ) ≤ frameSize c := by exact_mod_cast hsize
  simp only [upperFrameY]
  linarith

/-- The Figure S23 endpoint sends a deep right column to the reverse of its shallow left column.

Source: derived here. -/
theorem exchangeTurn_rightColumn (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) :
    (rightColumn l).map ((exchangeTurn c).H 1) = (leftColumn l).reverse := by
  simp only [leftColumn, List.reverse_reverse]
  apply List.map_congr_left
  intro p hp
  rw [exchangeTurn_apply, depthScaleMap_exchange_right (rightColumn_x_lower hp)
    (rightColumn_above_exchangeCutoff c l hsize hp)]
  rfl

@[simp] theorem halfTurn_scaleDepth_cancel (p : R3) :
    halfTurn (scaleDepth 3 (halfTurn (scaleDepth (1 / 3) p))) = p := by
  ext i
  fin_cases i <;>
    simp [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- The Figure S23 endpoint sends a shallow left column to the reverse of its deep right column.

Source: derived here. -/
theorem exchangeTurn_leftColumn (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) :
    (leftColumn l).map ((exchangeTurn c).H 1) = (rightColumn l).reverse := by
  simp only [leftColumn, List.map_reverse, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id (rightColumn l)]
  apply List.map_congr_left
  intro p hp
  have hx : (halfTurn (scaleDepth (1 / 3) p)) 0 ≤ -1 := by
    simpa [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply] using
      rightColumn_x_lower hp
  have hy : upperFrameY c + 1 ≤ (halfTurn (scaleDepth (1 / 3) p)) 1 := by
    simpa [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply] using
      rightColumn_above_exchangeCutoff c l hsize hp
  change (exchangeTurn c).H 1 (halfTurn (scaleDepth (1 / 3) p)) = p
  rw [exchangeTurn_apply, depthScaleMap_exchange_left hx hy,
    halfTurn_scaleDepth_cancel]

@[simp] theorem frameSize_exchange (c : Configuration) : frameSize c.exchange = frameSize c := by
  simp [frameSize, Configuration.exchange, max_comm]

@[simp] theorem upperFrameY_exchange (c : Configuration) :
    upperFrameY c.exchange = upperFrameY c := by
  simp [upperFrameY]

@[simp] theorem lowerFrameY_exchange (c : Configuration) :
    lowerFrameY c.exchange = lowerFrameY c := by
  simp [lowerFrameY]

/-- The Figure S23 endpoint is the rigid half-turn on every point below its cutoff band.

Source: derived here. -/
theorem exchangeTurn_apply_of_lower (c : Configuration) (p : R3)
    (hy : p 1 ≤ upperFrameY c) : (exchangeTurn c).H 1 p = halfTurn p := by
  rw [exchangeTurn_apply, depthScaleMap_exchange_lower hy]

/-- The Figure S23 endpoint is the rigid half-turn on the zero-depth projection plane.

Source: derived here. -/
theorem exchangeTurn_apply_of_zeroDepth (c : Configuration) (x y : ℝ) :
    (exchangeTurn c).H 1 (BraidClosure.mkR3 x y 0) =
      halfTurn (BraidClosure.mkR3 x y 0) := by
  rw [exchangeTurn_apply]
  congr 1
  ext i
  fin_cases i <;> simp [depthScaleMap, BraidClosure.mkR3, PiLp.toLp_apply]

private theorem redFrame_below {c : Configuration} {p : R3} (hp : p ∈ redFrame c) :
    p 1 ≤ upperFrameY c := by
  simp only [redFrame, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [lowerFrameY, BraidClosure.mkR3, PiLp.toLp_apply] <;> linarith

private theorem blackFrame_below {c : Configuration} {p : R3} (hp : p ∈ blackFrame c) :
    p 1 ≤ upperFrameY c := by
  simp only [blackFrame, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [lowerFrameY, BraidClosure.mkR3, PiLp.toLp_apply] <;> linarith

/-- Figure S23 swaps the lower red and black half-frames and reverses their traversal.

Source: derived here. -/
theorem exchangeTurn_redFrame (c : Configuration) :
    (redFrame c).map ((exchangeTurn c).H 1) = (blackFrame c.exchange).reverse := by
  calc
    (redFrame c).map ((exchangeTurn c).H 1) = (redFrame c).map halfTurn := by
      apply List.map_congr_left
      intro p hp
      exact exchangeTurn_apply_of_lower c p (redFrame_below hp)
    _ = (blackFrame c.exchange).reverse := by
      simp [redFrame, blackFrame, Configuration.exchange, halfTurn,
        lowerFrameY, upperFrameY, frameSize, max_comm, BraidClosure.mkR3]

/-- Figure S23 swaps the lower black and red half-frames and reverses their traversal.

Source: derived here. -/
theorem exchangeTurn_blackFrame (c : Configuration) :
    (blackFrame c).map ((exchangeTurn c).H 1) = (redFrame c.exchange).reverse := by
  calc
    (blackFrame c).map ((exchangeTurn c).H 1) = (blackFrame c).map halfTurn := by
      apply List.map_congr_left
      intro p hp
      exact exchangeTurn_apply_of_lower c p (blackFrame_below hp)
    _ = (redFrame c.exchange).reverse := by
      simp [redFrame, blackFrame, Configuration.exchange, halfTurn,
        lowerFrameY, upperFrameY, frameSize, max_comm, BraidClosure.mkR3]

/-- Figure S23 reverses the traversal of the blue zero-depth frame.

Source: derived here. -/
theorem exchangeTurn_blueFrame (c : Configuration) :
    blueFrame.map ((exchangeTurn c).H 1) = blueFrame.reverse := by
  simp only [blueFrame, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq, and_true]
  constructor
  · rw [exchangeTurn_apply_of_zeroDepth c (-7) 5]
    ext i
    fin_cases i <;> norm_num [halfTurn, BraidClosure.mkR3, PiLp.toLp_apply]
  · rw [exchangeTurn_apply_of_zeroDepth c 7 5]
    ext i
    fin_cases i <;> norm_num [halfTurn, BraidClosure.mkR3, PiLp.toLp_apply]

private theorem exchangeTurn_connectors (c : Configuration) :
    [BraidClosure.mkR3 (-1) (upperFrameY c) 0,
      BraidClosure.mkR3 1 (upperFrameY c) 0].map ((exchangeTurn c).H 1) =
    [BraidClosure.mkR3 (-1) (upperFrameY c.exchange) 0,
      BraidClosure.mkR3 1 (upperFrameY c.exchange) 0].reverse := by
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.cons.injEq, and_true]
  constructor
  · rw [exchangeTurn_apply_of_zeroDepth c (-1) (upperFrameY c), upperFrameY_exchange]
    ext i
    fin_cases i <;> norm_num [halfTurn, BraidClosure.mkR3, PiLp.toLp_apply]
  · rw [exchangeTurn_apply_of_zeroDepth c 1 (upperFrameY c), upperFrameY_exchange]
    ext i
    fin_cases i <;> norm_num [halfTurn, BraidClosure.mkR3, PiLp.toLp_apply]

/-- The Figure S23 endpoint reverses the closed polygonal traversal and cyclically moves the two
blue-frame vertices to the end.

Source: derived here. -/
theorem exchangeTurn_closedTemplateVertices (c : Configuration) :
    (closedTemplateVertices c).map ((exchangeTurn c).H 1) =
      (closedTemplateVertices c.exchange).reverse.rotate 2 := by
  have hred : boxSize c.red ≤ frameSize c := le_max_left _ _
  have hgreen : boxSize c.green ≤ frameSize c := le_max_right _ _
  have hconnect := exchangeTurn_connectors c
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.cons.injEq, and_true] at hconnect
  simp only [closedTemplateVertices, List.map_append, List.map_cons, List.map_nil]
  rw [exchangeTurn_redFrame, exchangeTurn_leftColumn c c.red hred,
    hconnect.1, hconnect.2, exchangeTurn_rightColumn c c.green hgreen,
    exchangeTurn_blackFrame, exchangeTurn_blueFrame]
  rw [List.rotate_eq_drop_append_take (by simp [blueFrame])]
  simp [List.reverse_append, blueFrame, Configuration.exchange]

/-- Edgewise affinity of the Figure S23 endpoint homeomorphism.

Source: derived here. -/
def ExchangeAffine (c : Configuration) (p q : R3) : Prop :=
  ∀ u : ℝ, u ∈ Set.Ico (0 : ℝ) 1 →
    (exchangeTurn c).H 1 (AffineMap.lineMap p q u) =
      AffineMap.lineMap ((exchangeTurn c).H 1 p) ((exchangeTurn c).H 1 q) u

private theorem halfTurn_lineMap (p q : R3) (u : ℝ) :
    halfTurn (AffineMap.lineMap p q u) =
      AffineMap.lineMap (halfTurn p) (halfTurn q) u := by
  ext i
  fin_cases i <;>
    simp [halfTurn, BraidClosure.mkR3, AffineMap.lineMap_apply_module,
      PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The S23 endpoint is affine on an edge contained in the zero-depth plane.

Source: derived here. -/
theorem exchangeAffine_of_zeroDepth (c : Configuration) {p q : R3}
    (hp : p 2 = 0) (hq : q 2 = 0) : ExchangeAffine c p q := by
  intro u hu
  have hz : (AffineMap.lineMap p q u) 2 = 0 := by
    simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hp, hq]
  rw [exchangeTurn_apply, exchangeTurn_apply, exchangeTurn_apply]
  have scaleZero (r : R3) (hr : r 2 = 0) :
      depthScaleMap (exchangeLog c) 1 r = r := by
    ext i
    fin_cases i <;> simp [depthScaleMap, PiLp.toLp_apply, hr]
  rw [scaleZero _ hz, scaleZero p hp, scaleZero q hq]
  exact halfTurn_lineMap p q u

/-- The S23 endpoint is affine on an edge lying below its cutoff band.

Source: derived here. -/
theorem exchangeAffine_of_lower (c : Configuration) {p q : R3}
    (hp : p 1 ≤ upperFrameY c) (hq : q 1 ≤ upperFrameY c) : ExchangeAffine c p q := by
  intro u hu
  have hy : (AffineMap.lineMap p q u) 1 ≤ upperFrameY c := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  rw [exchangeTurn_apply_of_lower c _ hy, exchangeTurn_apply_of_lower c p hp,
    exchangeTurn_apply_of_lower c q hq]
  exact halfTurn_lineMap p q u

/-- The S23 endpoint is affine on an edge in the deep right-column region.

Source: derived here. -/
theorem exchangeAffine_of_right (c : Configuration) {p q : R3}
    (hpx : 1 ≤ p 0) (hpy : upperFrameY c + 1 ≤ p 1)
    (hqx : 1 ≤ q 0) (hqy : upperFrameY c + 1 ≤ q 1) : ExchangeAffine c p q := by
  intro u hu
  have hx : 1 ≤ (AffineMap.lineMap p q u) 0 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  have hy : upperFrameY c + 1 ≤ (AffineMap.lineMap p q u) 1 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  rw [exchangeTurn_apply, exchangeTurn_apply, exchangeTurn_apply,
    depthScaleMap_exchange_right hx hy, depthScaleMap_exchange_right hpx hpy,
    depthScaleMap_exchange_right hqx hqy]
  ext i
  fin_cases i <;>
    simp [halfTurn, scaleDepth, BraidClosure.mkR3, AffineMap.lineMap_apply_module,
      PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The S23 endpoint is affine on an edge in the shallow left-column region.

Source: derived here. -/
theorem exchangeAffine_of_left (c : Configuration) {p q : R3}
    (hpx : p 0 ≤ -1) (hpy : upperFrameY c + 1 ≤ p 1)
    (hqx : q 0 ≤ -1) (hqy : upperFrameY c + 1 ≤ q 1) : ExchangeAffine c p q := by
  intro u hu
  have hx : (AffineMap.lineMap p q u) 0 ≤ -1 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  have hy : upperFrameY c + 1 ≤ (AffineMap.lineMap p q u) 1 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  rw [exchangeTurn_apply, exchangeTurn_apply, exchangeTurn_apply,
    depthScaleMap_exchange_left hx hy, depthScaleMap_exchange_left hpx hpy,
    depthScaleMap_exchange_left hqx hqy]
  ext i
  fin_cases i <;>
    simp [halfTurn, scaleDepth, BraidClosure.mkR3, AffineMap.lineMap_apply_module,
      PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The first left-column vertex is the shallow half-turn of the second lower-frame endpoint.

Source: derived here. -/
theorem leftColumn_head? (l : Loop) :
    (leftColumn l).head? = some (halfTurn (scaleDepth (1 / 3) (strandBottom l true))) := by
  rw [leftColumn, List.head?_reverse, List.getLast?_map, rightColumn_getLast?]
  rfl

/-- The final left-column vertex is the shallow half-turn of the first lower-frame endpoint.

Source: derived here. -/
theorem leftColumn_getLast? (l : Loop) :
    (leftColumn l).getLast? = some (halfTurn (scaleDepth (1 / 3) (strandBottom l false))) := by
  rw [leftColumn, List.getLast?_reverse, List.head?_map, rightColumn_head?]
  rfl

/-- Every vertex of a left-column loop template lies in the left half-space `x ≤ -1`.

Source: derived here. -/
theorem leftColumn_x_upper {l : Loop} {p : R3} (hp : p ∈ leftColumn l) : p 0 ≤ -1 := by
  rw [leftColumn, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply] using
    rightColumn_x_lower hq

/-- A left column whose box fits the common frame lies above the S23 cutoff band.

Source: derived here. -/
theorem leftColumn_above_exchangeCutoff (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) {p : R3} (hp : p ∈ leftColumn l) :
    upperFrameY c + 1 ≤ p 1 := by
  rw [leftColumn, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply] using
    rightColumn_above_exchangeCutoff c l hsize hq

private theorem isChain_exchangeAffine_of_zeroDepth (c : Configuration) {vertices : List R3}
    (h : ∀ p ∈ vertices, p 2 = 0) : vertices.IsChain (ExchangeAffine c) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact exchangeAffine_of_zeroDepth c (h _ (List.getElem_mem (by omega)))
    (h _ (List.getElem_mem (by omega)))

private theorem isChain_exchangeAffine_of_lower (c : Configuration) {vertices : List R3}
    (h : ∀ p ∈ vertices, p 1 ≤ upperFrameY c) : vertices.IsChain (ExchangeAffine c) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact exchangeAffine_of_lower c (h _ (List.getElem_mem (by omega)))
    (h _ (List.getElem_mem (by omega)))

/-- Every right-column edge is affine for the Figure S23 endpoint.

Source: derived here. -/
theorem rightColumn_isChain_exchangeAffine (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) : (rightColumn l).IsChain (ExchangeAffine c) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  apply exchangeAffine_of_right c
  · exact rightColumn_x_lower (List.getElem_mem (by omega))
  · exact rightColumn_above_exchangeCutoff c l hsize (List.getElem_mem (by omega))
  · exact rightColumn_x_lower (List.getElem_mem (by omega))
  · exact rightColumn_above_exchangeCutoff c l hsize (List.getElem_mem (by omega))

/-- Every left-column edge is affine for the Figure S23 endpoint.

Source: derived here. -/
theorem leftColumn_isChain_exchangeAffine (c : Configuration) (l : Loop)
    (hsize : boxSize l ≤ frameSize c) : (leftColumn l).IsChain (ExchangeAffine c) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  apply exchangeAffine_of_left c
  · exact leftColumn_x_upper (List.getElem_mem (by omega))
  · exact leftColumn_above_exchangeCutoff c l hsize (List.getElem_mem (by omega))
  · exact leftColumn_x_upper (List.getElem_mem (by omega))
  · exact leftColumn_above_exchangeCutoff c l hsize (List.getElem_mem (by omega))

/-- All consecutive edges of a source-shaped template are affine for its Figure S23 isotopy.

Source: derived here. -/
theorem closedTemplateVertices_isChain_exchangeAffine (c : Configuration) :
    (closedTemplateVertices c).IsChain (ExchangeAffine c) := by
  let upperLeft := BraidClosure.mkR3 (-1) (upperFrameY c) 0
  let upperRight := BraidClosure.mkR3 1 (upperFrameY c) 0
  let connectors := [upperLeft, upperRight]
  let pre := redFrame c ++ leftColumn c.red ++ connectors
  let post := blackFrame c ++ blueFrame
  have hred := isChain_exchangeAffine_of_lower c (fun _ hp => redFrame_below hp)
  have hleft := leftColumn_isChain_exchangeAffine c c.red (le_max_left _ _)
  have hconnect : connectors.IsChain (ExchangeAffine c) := by
    apply isChain_exchangeAffine_of_zeroDepth c
    intro p hp
    simp only [connectors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      norm_num [upperLeft, upperRight, BraidClosure.mkR3, PiLp.toLp_apply]
  have hleftConnect : (leftColumn c.red ++ connectors).IsChain (ExchangeAffine c) := by
    apply hleft.append hconnect
    intro p hp q hq
    rw [leftColumn_getLast?] at hp
    simp only [connectors, List.head?_cons, Option.mem_some_iff] at hq
    simp only [Option.mem_some_iff] at hp
    subst p
    subst q
    apply exchangeAffine_of_zeroDepth <;>
      norm_num [upperLeft, strandBottom, halfTurn, scaleDepth, BraidClosure.mkR3,
        PiLp.toLp_apply]
  have hpre : pre.IsChain (ExchangeAffine c) := by
    change (redFrame c ++ (leftColumn c.red ++ connectors)).IsChain (ExchangeAffine c)
    apply hred.append hleftConnect
    intro p hp q hq
    have hp' : p = BraidClosure.mkR3 (-3) (lowerFrameY c) 0 := by
      simpa [redFrame] using hp.symm
    have hleftne : leftColumn c.red ≠ [] := by
      simp [leftColumn, rightColumn, columnStrand, columnCore]
    rw [List.head?_append_of_ne_nil _ hleftne, leftColumn_head?] at hq
    simp only [Option.mem_some_iff] at hq
    subst p
    subst q
    apply exchangeAffine_of_zeroDepth <;>
      norm_num [strandBottom, halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
  have hright := rightColumn_isChain_exchangeAffine c c.green (le_max_right _ _)
  have hblack := isChain_exchangeAffine_of_lower c (fun _ hp => blackFrame_below hp)
  have hblue : blueFrame.IsChain (ExchangeAffine c) := by
    apply isChain_exchangeAffine_of_zeroDepth c
    intro p hp
    simp only [blueFrame, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
  have hpost : post.IsChain (ExchangeAffine c) := by
    change (blackFrame c ++ blueFrame).IsChain (ExchangeAffine c)
    apply hblack.append hblue
    intro p hp q hq
    have hp' : p = BraidClosure.mkR3 (-7) (lowerFrameY c - 3) 0 := by
      simpa [blackFrame] using hp.symm
    have hq' : q = BraidClosure.mkR3 (-7) 5 0 := by
      simpa [blueFrame] using hq.symm
    subst p
    subst q
    apply exchangeAffine_of_zeroDepth <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
  have hpreRight : (pre ++ rightColumn c.green).IsChain (ExchangeAffine c) := by
    apply hpre.append hright
    intro p hp q hq
    have hp' : p = upperRight := by simpa [pre, connectors] using hp.symm
    rw [rightColumn_head?] at hq
    simp only [Option.mem_some_iff] at hq
    subst p
    subst q
    apply exchangeAffine_of_zeroDepth <;>
      norm_num [upperRight, strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
  have hall : (pre ++ rightColumn c.green ++ post).IsChain (ExchangeAffine c) := by
    apply hpreRight.append hpost
    intro p hp q hq
    have hp' : p = strandBottom c.green true := by
      rw [List.getLast?_append_of_ne_nil pre] at hp
      · rw [rightColumn_getLast?] at hp
        simpa using hp.symm
      · intro hnil
        have := congrArg List.length hnil
        simp [rightColumn, columnStrand, columnCore] at this
    have hq' : q = BraidClosure.mkR3 3 (lowerFrameY c) 0 := by
      simpa [post, blackFrame] using hq.symm
    subst p
    subst q
    apply exchangeAffine_of_zeroDepth <;>
      norm_num [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
  simpa [closedTemplateVertices, pre, post, connectors, upperLeft, upperRight,
    List.append_assoc] using hall

/-- The cyclic closing edge is affine for every Figure S23 isotopy.

Source: derived here. -/
theorem closedTemplateVertices_closing_exchangeAffine (c : Configuration) :
    ∀ p ∈ (closedTemplateVertices c).getLast?,
      ∀ q ∈ (closedTemplateVertices c).head?, ExchangeAffine c p q := by
  intro p hp q hq
  rw [closedTemplateVertices_getLast?] at hp
  rw [closedTemplateVertices_head?] at hq
  simp only [Option.mem_some_iff] at hp hq
  subst p
  subst q
  apply exchangeAffine_of_zeroDepth <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every cyclic edge of a source-shaped template is affine for its Figure S23 isotopy.

Source: derived here. -/
theorem closedTemplateVertices_cyclic_exchangeAffine (c : Configuration)
    (i : Fin (closedTemplateVertices c).length) :
    ExchangeAffine c ((closedTemplateVertices c).get i)
      ((closedTemplateVertices c).get (nextIndex (closedTemplateVertices c) i)) :=
  cyclicEdge_of_isChain (closedTemplateVertices_isChain_exchangeAffine c)
    (closedTemplateVertices_closing_exchangeAffine c) i

/-- On one full period, Figure S23 carries the source parametrization to the polygon with its
mapped vertices.

Source: derived here. -/
theorem exchangeTurn_closedTemplate_plCurve (c : Configuration) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c).length : ℝ)) :
    (exchangeTurn c).H 1 (plCurve (closedTemplateVertices c) t) =
      plCurve ((closedTemplateVertices c).map ((exchangeTurn c).H 1)) t := by
  let source := closedTemplateVertices c
  have hlen : (source.map ((exchangeTurn c).H 1)).length = source.length := by simp
  apply plCurve_map_of_edges source (source.map ((exchangeTurn c).H 1))
    ((exchangeTurn c).H 1) hlen
  · intro i u hu
    have haff : ExchangeAffine c (source.get i) (source.get (nextIndex source i)) := by
      simpa [source] using closedTemplateVertices_cyclic_exchangeAffine c i
    have hget (j : Fin source.length) :
        (source.map ((exchangeTurn c).H 1)).get (Fin.cast hlen.symm j) =
          (exchangeTurn c).H 1 (source.get j) := by
      simp
    have hnext : nextIndex (source.map ((exchangeTurn c).H 1)) (Fin.cast hlen.symm i) =
        Fin.cast hlen.symm (nextIndex source i) := by
      apply Fin.ext
      simp [nextIndex]
    rw [hget i, hnext, hget (nextIndex source i)]
    exact haff u hu
  · exact ht

/-- Figure S23 carries the entire polygonal image onto the loop-exchanged template image.

Source: derived here. -/
theorem exchangeTurn_closedTemplate_image (c : Configuration) :
    (exchangeTurn c).H 1 '' (closedTemplate c).image =
      (closedTemplate c.exchange).image := by
  let source := closedTemplateVertices c
  let mapped := source.map ((exchangeTurn c).H 1)
  let target := closedTemplateVertices c.exchange
  have hvertices : mapped = target.reverse.rotate 2 := by
    simpa [source, mapped, target] using exchangeTurn_closedTemplateVertices c
  have himage :
      (exchangeTurn c).H 1 ''
          (plCurve source '' Set.Ico (0 : ℝ) (source.length : ℝ)) =
        plCurve mapped '' Set.Ico (0 : ℝ) (mapped.length : ℝ) := by
    have hlen : mapped.length = source.length := by simp [mapped]
    rw [Set.image_image, hlen]
    apply Set.image_congr
    intro t ht
    have ht' : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices c).length : ℝ) := by
      simpa [source] using ht
    simpa [Function.comp_apply, source, mapped] using exchangeTurn_closedTemplate_plCurve c ht'
  change (exchangeTurn c).H 1 ''
      (plCurve source '' Set.Ico (0 : ℝ) (source.length : ℝ)) =
    plCurve target '' Set.Ico (0 : ℝ) (target.length : ℝ)
  calc
    _ = plCurve mapped '' Set.Ico (0 : ℝ) (mapped.length : ℝ) := himage
    _ = plCurve (target.reverse.rotate 2) ''
        Set.Ico (0 : ℝ) ((target.reverse.rotate 2).length : ℝ) := by rw [hvertices]
    _ = plCurve target.reverse '' Set.Ico (0 : ℝ) (target.reverse.length : ℝ) :=
      plCurve_image_rotate target.reverse 2
    _ = plCurve target '' Set.Ico (0 : ℝ) (target.length : ℝ) :=
      plCurve_image_reverse target

/-- Figure S23 is a genuine unoriented ambient isotopy between every template and its loop
exchange.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(1) and Fig. S23, p. 10. The explicit ambient isotopy is derived here. -/
theorem closedTemplate_isotopic_exchange (c : Configuration) :
    (closedTemplate c).Isotopic (closedTemplate c.exchange) :=
  ⟨exchangeTurn c, exchangeTurn_closedTemplate_image c⟩

/-- Figure S24 turns the green loop from either source chart.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(2) and Fig. S24, pp. 10–11. The explicit ambient isotopy is derived here. -/
theorem closedTemplate_isotopic_turnGreen (c : Configuration) :
    (closedTemplate c).Isotopic
      (closedTemplate ⟨c.crossing, c.red, c.green.turn⟩) := by
  obtain ⟨e, red, ⟨s, a⟩⟩ := c
  cases s
  · exact closedTemplate_R_isotopic_turn e red a
  · have h := closedTemplate_R_isotopic_turn e red (a + 1)
    change (closedTemplate ⟨e, red, ⟨.L, a⟩⟩).Isotopic
      (closedTemplate ⟨e, red, ⟨.R, a + 1⟩⟩)
    simpa [Loop.turn] using h.symm

/-- Conjugating Figure S24 by Figure S23 turns the red loop from either source chart.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(2) and Fig. S24, pp. 10–11. The conjugated ambient isotopy is derived here. -/
theorem closedTemplate_isotopic_turnRed (c : Configuration) :
    (closedTemplate c).Isotopic
      (closedTemplate ⟨c.crossing, c.red.turn, c.green⟩) := by
  have h₁ := closedTemplate_isotopic_exchange c
  have h₂ := closedTemplate_isotopic_turnGreen c.exchange
  have h₃ := closedTemplate_isotopic_exchange
    (⟨c.crossing, c.green, c.red.turn⟩ : Configuration)
  exact h₁.trans (h₂.trans (by simpa [Configuration.exchange] using h₃))

/-- The geometric family realizes the quarter-turn generator of the existing coordinate action.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(1)–(2), combined in the proof of Theorem 1, p. 11. -/
theorem closedTemplate_isotopic_rotate (c : Configuration) :
    (closedTemplate c).Isotopic
      (closedTemplate ((DihedralGroup.r 1 : DihedralGroup 4) • c)) := by
  obtain ⟨e, red, green⟩ := c
  change (closedTemplate ⟨e, red, green⟩).Isotopic
    (closedTemplate ⟨e, green.turn, red⟩)
  exact (closedTemplate_isotopic_exchange ⟨e, red, green⟩).trans
    (by simpa [Configuration.exchange] using
      closedTemplate_isotopic_turnRed (⟨e, green, red⟩ : Configuration))

/-- The geometric family realizes the loop-exchange generator of the existing coordinate action.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(1)–(2), combined in the proof of Theorem 1, p. 11. -/
theorem closedTemplate_isotopic_smul_exchange (c : Configuration) :
    (closedTemplate c).Isotopic
      (closedTemplate ((DihedralGroup.sr 0 : DihedralGroup 4) • c)) := by
  obtain ⟨e, red, green⟩ := c
  change (closedTemplate ⟨e, red, green⟩).Isotopic
    (closedTemplate ⟨e, green, red⟩)
  exact closedTemplate_isotopic_exchange _

/-- Ambient knot types are image subsets modulo unoriented topological ambient isotopy.

Source: derived here. -/
def AmbientKnotSetoid : Setoid (Set R3) where
  r := Set.UnorientedTopAmbIsotopic
  iseqv := {
    refl := Set.UnorientedTopAmbIsotopic.refl
    symm := fun h => Set.UnorientedTopAmbIsotopic.symm h
    trans := fun h₁ h₂ => Set.UnorientedTopAmbIsotopic.trans h₁ h₂
  }

abbrev AmbientKnotType := Quotient AmbientKnotSetoid

/-- Genuine ambient-isotopy type of the explicit source-shaped polygonal template.

Source: derived here. -/
noncomputable def geometricType (c : Configuration) : AmbientKnotType :=
  Quotient.mk AmbientKnotSetoid (closedTemplate c).image

/-- Reflection in the projection plane induces mirror image on ambient knot types.

Source: derived here. -/
noncomputable def mirrorGeometricType : AmbientKnotType → AmbientKnotType :=
  Quotient.map (fun A : Set R3 => reflectDepth '' A)
    (fun _ _ h => Set.UnorientedTopAmbIsotopic.image_reflectDepth h)

/-- Equality of geometric types is exactly the unoriented ambient-isotopy relation used throughout
this construction.

Source: derived here. -/
theorem geometricType_eq_iff_isotopic (c d : Configuration) :
    geometricType c = geometricType d ↔ (closedTemplate c).Isotopic (closedTemplate d) := by
  change Quotient.mk AmbientKnotSetoid (closedTemplate c).image =
      Quotient.mk AmbientKnotSetoid (closedTemplate d).image ↔ _
  rw [Quotient.eq_iff_equiv]
  rfl

@[simp] theorem geometricType_mirror (c : Configuration) :
    geometricType c.mirror = mirrorGeometricType (geometricType c) := by
  change Quotient.mk AmbientKnotSetoid (closedTemplate c.mirror).image =
    Quotient.mk AmbientKnotSetoid (reflectDepth '' (closedTemplate c).image)
  rw [reflectDepth_closedTemplate_image]

/-- Geometric realization of Flapan--He--Wong Theorem 1: every coordinate in the eight-element
family has the same genuine ambient knot type, and each reflected coordinate has its mirror type.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, Theorem 1. The
explicit polygonal realization and ambient-isotopy proof are derived here. -/
theorem geometric_sixteenfold_equivalence {e : Crossing} {a b : ℤ} {x y : Configuration}
    (hx : x ∈ family e a b) (hy : y ∈ family e a b) :
    geometricType y = geometricType x ∧
      geometricType y.mirror = mirrorGeometricType (geometricType x) := by
  apply sixteenfold_equivalence geometricType mirrorGeometricType
  · intro c
    exact geometricType_eq_iff_isotopic _ _ |>.2 (closedTemplate_isotopic_rotate c).symm
  · intro c
    exact geometricType_eq_iff_isotopic _ _ |>.2
      (closedTemplate_isotopic_smul_exchange c).symm
  · exact geometricType_mirror
  · exact hx
  · exact hy

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
