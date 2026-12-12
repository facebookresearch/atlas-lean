/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateS24

/-!
# Uniform polygonal loop-flipping templates

This file gives source-shaped polygonal coordinates for every closed template `XY(ε,a,b)` in the
SI Appendix of Flapan--He--Wong. Each loop column has a vertical twist box, the height-localized
Figure S24 flip zone, two legs, and an explicit cap. The left column is the half-turned, shallow
copy of the corresponding right column. A symmetric six-lane frame carries the red--black crossing
and closes across the blue arc.

The twist box contains exactly the signed number of crossings drawn in the source convention. The
box size is unchanged by `R(a) ↔ L(a-1)`, while the separate flip zone supplies or removes the one
crossing in Figure S24.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open TemplateGeometry

/-- Odd phase associated to the right-chart twist coordinate.

Source: derived here. -/
def loopPhase (l : Loop) : ℤ := 2 * l.rightTwists - 1

@[simp] theorem loopPhase_turn (l : Loop) : loopPhase l.turn = loopPhase l := by
  simp [loopPhase]

@[simp] theorem loopPhase_reflect (l : Loop) : loopPhase l.reflect = -loopPhase l := by
  obtain ⟨s, a⟩ := l
  cases s <;> simp [loopPhase, Loop.reflect, Loop.rightTwists] <;> omega

/-- A loop phase is always odd, hence nonzero.

Source: derived here. -/
theorem loopPhase_ne_zero (l : Loop) : loopPhase l ≠ 0 := by
  unfold loopPhase
  omega

/-- Whether the source twist box has positive crossings.

Source: derived here. -/
def boxPositive (l : Loop) : Bool := decide (1 ≤ l.rightTwists)

@[simp] theorem boxPositive_turn (l : Loop) : boxPositive l.turn = boxPositive l := by
  simp [boxPositive]

/-- Number of two-level crossing cells in the source twist box. The remaining side-dependent
crossing, when present, lies in the separate Figure S24 flip zone.

Source: derived here. -/
def boxSize (l : Loop) : ℕ := (loopPhase l).natAbs / 2

@[simp] theorem boxSize_turn (l : Loop) : boxSize l.turn = boxSize l := by
  simp [boxSize]

@[simp] theorem boxSize_reflect (l : Loop) : boxSize l.reflect = boxSize l := by
  simp [boxSize]

/-- The two lanes of the right-hand loop column.

Source: derived here. -/
def rightLane (opposite : Bool) : ℝ := if opposite then 3 else 1

/-- A tracked strand changes lanes after each crossing cell.

Source: derived here. -/
def strandLane (opposite : Bool) (k : ℕ) : ℝ :=
  if k % 2 = 0 then rightLane opposite else rightLane (!opposite)

/-- Depth of a tracked strand after `k` crossing cells.

Source: derived here. -/
def strandDepth (l : Loop) (opposite : Bool) (k : ℕ) : ℝ :=
  let d : ℝ := if k % 2 = 0 then (if boxPositive l then 3 else -3)
    else -(if boxPositive l then 3 else -3)
  if opposite then -d else d

/-- The flip zone contains a crossing precisely in the two charts where Figure S24 removes it.

Source: derived here. -/
def zoneCrosses (l : Loop) : Bool :=
  match l.side with
  | .R => boxPositive l
  | .L => !(boxPositive l)

/-- Number of lane changes through the twist box and the optional flip-zone crossing.

Source: derived here. -/
def topStep (l : Loop) : ℕ := boxSize l + if zoneCrosses l then 1 else 0

/-- Bottom endpoint of one tracked right-column strand.

Source: derived here. -/
noncomputable def strandBottom (l : Loop) (opposite : Bool) : R3 :=
  BraidClosure.mkR3 (rightLane opposite) (1 - 2 * (boxSize l : ℝ)) 0

/-- Top of the initial depth ramp and bottom of the first crossing cell.

Source: derived here. -/
noncomputable def strandRamp (l : Loop) (opposite : Bool) : R3 :=
  BraidClosure.mkR3 (rightLane opposite) (2 - 2 * (boxSize l : ℝ))
    (strandDepth l opposite 0)

/-- Crossing endpoint in cell `k`. Its depth is constant across the crossing.

Source: derived here. -/
noncomputable def cellCross (l : Loop) (opposite : Bool) (k : ℕ) : R3 :=
  BraidClosure.mkR3 (strandLane opposite (k + 1))
    (3 - 2 * (boxSize l : ℝ) + 2 * (k : ℝ)) (strandDepth l opposite k)

/-- Depth-swap endpoint in cell `k`. The lane is fixed while the depth changes sign.

Source: derived here. -/
noncomputable def cellSwap (l : Loop) (opposite : Bool) (k : ℕ) : R3 :=
  BraidClosure.mkR3 (strandLane opposite (k + 1))
    (4 - 2 * (boxSize l : ℝ) + 2 * (k : ℝ)) (strandDepth l opposite (k + 1))

/-- Top endpoint of the lower twist box.

Source: derived here. -/
noncomputable def boxTop (l : Loop) (opposite : Bool) : R3 :=
  BraidClosure.mkR3 (strandLane opposite (boxSize l)) 2
    (strandDepth l opposite (boxSize l))

/-- Top of the localized Figure S24 zone.

Source: derived here. -/
noncomputable def zoneTop (l : Loop) (opposite : Bool) : R3 :=
  BraidClosure.mkR3 (strandLane opposite (topStep l)) 3
    (strandDepth l opposite (boxSize l))

/-- Top of a column leg, where it meets the cap.

Source: derived here. -/
noncomputable def legTop (l : Loop) (opposite : Bool) : R3 :=
  BraidClosure.mkR3 (strandLane opposite (topStep l)) 6
    (strandDepth l opposite (boxSize l))

/-- One tracked strand through the lower ramp and all twist-box crossing cells.

Source: derived here. -/
noncomputable def columnCore (l : Loop) (opposite : Bool) : List R3 :=
  [strandBottom l opposite, strandRamp l opposite] ++
    ((List.range (boxSize l)).flatMap fun k => [cellCross l opposite k, cellSwap l opposite k])

/-- One tracked strand from the frame, through all twist cells and the flip zone, to its cap leg.

Source: derived here. -/
noncomputable def columnStrand (l : Loop) (opposite : Bool) : List R3 :=
  columnCore l opposite ++ [zoneTop l opposite, legTop l opposite]

/-- Right-side cap before choosing the traversal direction.

Source: derived here. -/
noncomputable def rightCap : List R3 :=
  [BraidClosure.mkR3 1 6 (-3), BraidClosure.mkR3 1 7 (-(5 / 2)),
   BraidClosure.mkR3 2 8 (-(3 / 2)), BraidClosure.mkR3 2 9 0,
   BraidClosure.mkR3 2 8 (3 / 2), BraidClosure.mkR3 3 7 (5 / 2),
   BraidClosure.mkR3 3 6 3]

/-- Left-side cap is the exact final image of the right cap under the Figure S24 shear.

Source: derived here. -/
noncomputable def leftCap : List R3 := rightCap.map (hookTurn.H 1)

noncomputable def loopCap : Side → List R3
  | .R => rightCap
  | .L => leftCap

/-- Whether the canonical cap order starts at the first tracked strand.

Source: derived here. -/
def capForward (l : Loop) : Bool :=
  match l.side with
  | .R => decide (topStep l % 2 = 0)
  | .L => decide (topStep l % 2 = 1)

/-- Cap oriented to continue from the first tracked strand to the second.

Source: derived here. -/
noncomputable def orientedCap (l : Loop) : List R3 :=
  if capForward l then loopCap l.side else (loopCap l.side).reverse

/-- Complete source-shaped right column, traversed bottom-up along the first strand and bottom-down
along the second.

Source: derived here. -/
noncomputable def rightColumn (l : Loop) : List R3 :=
  columnStrand l false ++ (orientedCap l).tail ++ (columnStrand l true).reverse.tail

/-- Exact half-turn about the vertical axis.

Source: derived here. -/
noncomputable def halfTurn (p : R3) : R3 := BraidClosure.mkR3 (-p 0) (p 1) (-p 2)

/-- Constant depth rescaling used to make the left column shallow.

Source: derived here. -/
noncomputable def scaleDepth (s : ℝ) (p : R3) : R3 := BraidClosure.mkR3 (p 0) (p 1) (s * p 2)

/-- Left column: reverse traversal of the half-turned one-third-depth right column.

Source: derived here. -/
noncomputable def leftColumn (l : Loop) : List R3 :=
  ((rightColumn l).map (halfTurn ∘ scaleDepth (1 / 3))).reverse

/-- Sign of the unique red--black crossing.

Source: derived here. -/
def crossingDepth : Crossing → ℝ | .pos => 1 | .neg => -1

/-- Maximum twist-box size, which sets the common lower frame height.

Source: derived here. -/
def frameSize (c : Configuration) : ℕ := max (boxSize c.red) (boxSize c.green)

def upperFrameY (c : Configuration) : ℝ := -2 * (frameSize c : ℝ)

def lowerFrameY (c : Configuration) : ℝ := upperFrameY c - 1

/-- Red half of the lower crossing frame.

Source: derived here. -/
noncomputable def redFrame (c : Configuration) : List R3 :=
  let y := lowerFrameY c
  [BraidClosure.mkR3 7 (y - 3) 0, BraidClosure.mkR3 3 (y - 3) 0,
   BraidClosure.mkR3 1 (y - 2) (-crossingDepth c.crossing),
   BraidClosure.mkR3 (-1) (y - 1) (-crossingDepth c.crossing),
   BraidClosure.mkR3 (-3) y 0]

/-- Black half of the lower crossing frame.

Source: derived here. -/
noncomputable def blackFrame (c : Configuration) : List R3 :=
  let y := lowerFrameY c
  [BraidClosure.mkR3 3 y 0,
   BraidClosure.mkR3 1 (y - 1) (crossingDepth c.crossing),
   BraidClosure.mkR3 (-1) (y - 2) (crossingDepth c.crossing),
   BraidClosure.mkR3 (-3) (y - 3) 0, BraidClosure.mkR3 (-7) (y - 3) 0]

/-- Blue closing arc across the top of the frame.

Source: derived here. -/
noncomputable def blueFrame : List R3 :=
  [BraidClosure.mkR3 (-7) 5 0, BraidClosure.mkR3 7 5 0]

/-- Explicit six-lane closed-template vertices in source traversal order.

Source: derived here. -/
noncomputable def closedTemplateVertices (c : Configuration) : List R3 :=
  redFrame c ++ leftColumn c.red ++
    [BraidClosure.mkR3 (-1) (upperFrameY c) 0,
     BraidClosure.mkR3 1 (upperFrameY c) 0] ++
    rightColumn c.green ++ blackFrame c ++ blueFrame

/-- Uniform explicit polygonal model of the closed source template `XY(ε,a,b)`.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, Supplementary
Figs. S1–S3. Exact polygonal coordinates are derived here. -/
noncomputable def closedTemplate (c : Configuration) : PLKnot where
  vertices := closedTemplateVertices c
  three_le := by simp [closedTemplateVertices, redFrame]

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
