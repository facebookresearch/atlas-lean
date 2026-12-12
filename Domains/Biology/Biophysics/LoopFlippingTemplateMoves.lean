/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateFamily

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Ambient moves of the uniform loop-flipping templates

The coordinate equalities in this file establish the Figure S24 loop turn, reflection, and Figure
S23 loop exchange for the explicit source-shaped family. No move is stored as witness data.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open TemplateGeometry

/-- The Figure S24 shear fixes every point at or below the twist-box ceiling.

Source: derived here. -/
theorem hookTurn_apply_of_height {p : R3} (h : p 1 ≤ 2) : hookTurn.H 1 p = p := by
  have hbeta : hookBeta (p 1) = 0 := by
    rw [hookBeta, clamp, min_eq_right (by linarith), max_eq_left (by linarith)]
  ext i
  fin_cases i <;>
    simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      hookDisplacement, PiLp.toLp_apply, hbeta]

/-- Side turns do not change the lower twist-box vertices.

Source: derived here. -/
theorem columnCore_turn (l : Loop) (opposite : Bool) :
    columnCore l.turn opposite = columnCore l opposite := by
  simp [columnCore, strandBottom, strandRamp, cellCross, cellSwap, strandDepth]

/-- Every vertex of the lower twist box is fixed by the Figure S24 shear.

Source: derived here. -/
theorem hookTurn_columnCore_fixed (l : Loop) (opposite : Bool) :
    (columnCore l opposite).map (hookTurn.H 1) = columnCore l opposite := by
  conv_rhs => rw [← List.map_id (columnCore l opposite)]
  apply List.map_congr_left
  intro p hp
  simp only [columnCore, List.mem_append, List.mem_flatMap, List.mem_range] at hp
  rcases hp with hp | ⟨k, hk, hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · apply hookTurn_apply_of_height
      simp [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
      have hm : (0 : ℝ) ≤ (boxSize l : ℝ) := by positivity
      linarith
    · apply hookTurn_apply_of_height
      simp [strandRamp, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · apply hookTurn_apply_of_height
      simp [cellCross, BraidClosure.mkR3, PiLp.toLp_apply]
      have hk' : k + 1 ≤ boxSize l := Nat.succ_le_iff.mpr hk
      have : (k : ℝ) + 1 ≤ (boxSize l : ℝ) := by exact_mod_cast hk'
      linarith
    · apply hookTurn_apply_of_height
      simp [cellSwap, BraidClosure.mkR3, PiLp.toLp_apply]
      have hk' : k + 1 ≤ boxSize l := Nat.succ_le_iff.mpr hk
      have : (k : ℝ) + 1 ≤ (boxSize l : ℝ) := by exact_mod_cast hk'
      linarith

/-- The cap traversal choice is unchanged by the Figure S24 right-to-left turn.

Source: derived here. -/
@[simp] theorem capForward_turn_R (a : ℤ) :
    capForward (Loop.turn ⟨.R, a⟩) = capForward ⟨.R, a⟩ := by
  let l : Loop := ⟨.R, a⟩
  have hz : zoneCrosses l.turn = !(boxPositive l) := by
    unfold zoneCrosses
    have hside : l.turn.side = .L := by rfl
    rw [hside, boxPositive_turn]
  have hz₀ : zoneCrosses l = boxPositive l := by rfl
  change decide (topStep l.turn % 2 = 1) = decide (topStep l % 2 = 0)
  simp only [topStep]
  simp only [boxSize_turn, hz, hz₀]
  cases boxPositive l <;> simp [Nat.add_mod] <;> omega

/-- The final shear sends a right-side cap, with its traversal direction, to the left-side cap of
`l.turn`.

Source: derived here. -/
theorem hookTurn_orientedCap (a : ℤ) :
    (orientedCap ⟨.R, a⟩).map (hookTurn.H 1) = orientedCap (Loop.turn ⟨.R, a⟩) := by
  rw [orientedCap, orientedCap, capForward_turn_R]
  split <;> simp [Loop.turn, loopCap, leftCap, List.map_reverse]

/-- The final shear carries the top of each right-chart flip zone to the corresponding left-chart
zone top.

Source: derived here. -/
theorem hookTurn_zoneTop_R (a : ℤ) (opposite : Bool) :
    hookTurn.H 1 (zoneTop ⟨.R, a⟩ opposite) = zoneTop (Loop.turn ⟨.R, a⟩) opposite := by
  let l : Loop := ⟨.R, a⟩
  change hookTurn.H 1 (zoneTop l opposite) = zoneTop l.turn opposite
  have hs : boxSize l.turn = boxSize l := boxSize_turn l
  have hbp : boxPositive l.turn = boxPositive l := boxPositive_turn l
  have hz₀ : zoneCrosses l = boxPositive l := by rfl
  have hz₁ : zoneCrosses l.turn = !(boxPositive l) := by
    unfold zoneCrosses
    have hside : l.turn.side = .L := by rfl
    rw [hside, hbp]
  cases opposite <;> cases hp : boxPositive l <;> ext i <;> fin_cases i <;>
    simp only [hookTurn, TopAmbientIsotopy.horizontalShear, zoneTop, BraidClosure.mkR3,
      Fin.val_eq_zero_iff, Fin.isValue, strandLane, topStep, hz₀, hp, Bool.false_eq_true,
      ↓reduceIte, add_zero, rightLane, Bool.not_false, Bool.not_true, strandDepth, neg_neg,
      horizontalShearMap, hookDisplacement, hookBeta, clamp, one_ne_zero,
      Fin.coe_ofNat_eq_mod, Nat.one_mod, neg_mul, hookSigma, Fin.reduceEq, Nat.mod_succ,
      OfNat.ofNat_ne_one, mul_neg, one_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs, hz₁,
      Nat.add_mod, dvd_refl, Nat.mod_mod_of_dvd, hbp] <;>
    split_ifs <;> (try omega) <;>
      norm_num at *

/-- The same final shear carries each right-chart leg top to the left-chart leg top.

Source: derived here. -/
theorem hookTurn_legTop_R (a : ℤ) (opposite : Bool) :
    hookTurn.H 1 (legTop ⟨.R, a⟩ opposite) = legTop (Loop.turn ⟨.R, a⟩) opposite := by
  let l : Loop := ⟨.R, a⟩
  change hookTurn.H 1 (legTop l opposite) = legTop l.turn opposite
  have hs : boxSize l.turn = boxSize l := boxSize_turn l
  have hbp : boxPositive l.turn = boxPositive l := boxPositive_turn l
  have hz₀ : zoneCrosses l = boxPositive l := by rfl
  have hz₁ : zoneCrosses l.turn = !(boxPositive l) := by
    unfold zoneCrosses
    have hside : l.turn.side = .L := by rfl
    rw [hside, hbp]
  cases opposite <;> cases hp : boxPositive l <;> ext i <;> fin_cases i <;>
    simp only [hookTurn, TopAmbientIsotopy.horizontalShear, legTop, BraidClosure.mkR3,
      Fin.val_eq_zero_iff, Fin.isValue, strandLane, topStep, hz₀, hp, Bool.false_eq_true,
      ↓reduceIte, add_zero, rightLane, Bool.not_false, Bool.not_true, strandDepth, neg_neg,
      horizontalShearMap, hookDisplacement, hookBeta, clamp, one_ne_zero,
      Fin.coe_ofNat_eq_mod, Nat.one_mod, neg_mul, hookSigma, Fin.reduceEq, Nat.mod_succ,
      OfNat.ofNat_ne_one, mul_neg, one_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs, hz₁,
      Nat.add_mod, dvd_refl, Nat.mod_mod_of_dvd, hbp] <;>
    split_ifs <;> (try omega) <;>
      norm_num at *

/-- Figure S24 sends each complete right-chart strand to the corresponding left-chart strand.

Source: derived here. -/
theorem hookTurn_columnStrand_R (a : ℤ) (opposite : Bool) :
    (columnStrand ⟨.R, a⟩ opposite).map (hookTurn.H 1) =
      columnStrand (Loop.turn ⟨.R, a⟩) opposite := by
  simp only [columnStrand, List.map_append, List.map_cons, List.map_nil]
  rw [hookTurn_columnCore_fixed, hookTurn_zoneTop_R, hookTurn_legTop_R,
    columnCore_turn]

/-- Figure S24 sends the complete right loop column to the corresponding left loop column.

Source: derived here. -/
theorem hookTurn_rightColumn_R (a : ℤ) :
    (rightColumn ⟨.R, a⟩).map (hookTurn.H 1) = rightColumn (Loop.turn ⟨.R, a⟩) := by
  simp only [rightColumn, List.map_append, List.map_tail, List.map_reverse]
  rw [hookTurn_columnStrand_R, hookTurn_orientedCap, hookTurn_columnStrand_R]

/-- Every tracked box strand has depth exactly three in absolute value.

Source: derived here. -/
@[simp] theorem abs_strandDepth (l : Loop) (opposite : Bool) (k : ℕ) :
    |strandDepth l opposite k| = 3 := by
  unfold strandDepth
  split <;> split <;> split <;> norm_num

/-- Every lower twist-box vertex has depth at most three.

Source: derived here. -/
theorem columnCore_depth {l : Loop} {opposite : Bool} {p : R3}
    (hp : p ∈ columnCore l opposite) : |p 2| ≤ 3 := by
  simp only [columnCore, List.mem_append, List.mem_flatMap, List.mem_range] at hp
  rcases hp with hp | ⟨k, hk, hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [strandBottom, strandRamp, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [cellCross, cellSwap, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every complete column strand has depth at most three.

Source: derived here. -/
theorem columnStrand_depth {l : Loop} {opposite : Bool} {p : R3}
    (hp : p ∈ columnStrand l opposite) : |p 2| ≤ 3 := by
  simp only [columnStrand, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with hp | rfl | rfl
  · exact columnCore_depth hp
  · simp [zoneTop, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp [legTop, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every right-cap vertex has depth at most three.

Source: derived here. -/
theorem rightCap_depth {p : R3} (hp : p ∈ rightCap) : |p 2| ≤ 3 := by
  simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every left-cap vertex has depth at most three.

Source: derived here. -/
theorem leftCap_depth {p : R3} (hp : p ∈ leftCap) : |p 2| ≤ 3 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have h := rightCap_depth hq
  simpa [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
    PiLp.toLp_apply] using h

/-- Every oriented cap vertex has depth at most three.

Source: derived here. -/
theorem orientedCap_depth {l : Loop} {p : R3} (hp : p ∈ orientedCap l) : |p 2| ≤ 3 := by
  obtain ⟨s, a⟩ := l
  cases s
  · simp only [orientedCap, loopCap] at hp
    split at hp
    · exact rightCap_depth hp
    · exact rightCap_depth (List.mem_reverse.mp hp)
  · simp only [orientedCap, loopCap] at hp
    split at hp
    · exact leftCap_depth hp
    · exact leftCap_depth (List.mem_reverse.mp hp)

/-- Every right-column vertex has depth at most three.

Source: derived here. -/
theorem rightColumn_depth {l : Loop} {p : R3} (hp : p ∈ rightColumn l) : |p 2| ≤ 3 := by
  simp only [rightColumn, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact columnStrand_depth hp
  · exact orientedCap_depth (List.mem_of_mem_tail hp)
  · exact columnStrand_depth (List.mem_reverse.mp (List.mem_of_mem_tail hp))

/-- The shear fixes the central depth slab containing the entire left column and frame.

Source: derived here. -/
theorem hookTurn_apply_of_depth {p : R3} (hlo : -(3 / 2 : ℝ) ≤ p 2)
    (hhi : p 2 ≤ 3 / 2) : hookTurn.H 1 p = p := by
  have hsigma : hookSigma (p 2) = 0 := by
    rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  ext i
  fin_cases i <;>
    simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      hookDisplacement, PiLp.toLp_apply, hsigma]

/-- The shallow left column is pointwise fixed by Figure S24.

Source: derived here. -/
theorem hookTurn_leftColumn_fixed (l : Loop) :
    (leftColumn l).map (hookTurn.H 1) = leftColumn l := by
  conv_rhs => rw [← List.map_id (leftColumn l)]
  apply List.map_congr_left
  intro p hp
  rw [leftColumn, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hq' := rightColumn_depth hq
  rw [abs_le] at hq'
  apply hookTurn_apply_of_depth
  · simp [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
    linarith
  · simp [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
    linarith

/-- The lower red half-frame is pointwise fixed by Figure S24.

Source: derived here. -/
theorem hookTurn_redFrame_fixed (c : Configuration) :
    (redFrame c).map (hookTurn.H 1) = redFrame c := by
  obtain ⟨e, r, g⟩ := c
  cases e <;> simp only [redFrame, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  all_goals repeat' apply And.intro
  all_goals apply hookTurn_apply_of_depth <;>
    norm_num [crossingDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- The lower black half-frame is pointwise fixed by Figure S24.

Source: derived here. -/
theorem hookTurn_blackFrame_fixed (c : Configuration) :
    (blackFrame c).map (hookTurn.H 1) = blackFrame c := by
  obtain ⟨e, r, g⟩ := c
  cases e <;> simp only [blackFrame, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  all_goals repeat' apply And.intro
  all_goals apply hookTurn_apply_of_depth <;>
    norm_num [crossingDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- The blue closing frame is pointwise fixed by Figure S24.

Source: derived here. -/
theorem hookTurn_blueFrame_fixed : blueFrame.map (hookTurn.H 1) = blueFrame := by
  simp only [blueFrame, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor <;> apply hookTurn_apply_of_depth <;>
    norm_num [BraidClosure.mkR3, PiLp.toLp_apply]

/-- Figure S24 maps every source-shaped closed-template vertex to the corresponding vertex after a
right-to-left green-loop turn.

Source: derived here. -/
theorem hookTurn_closedTemplateVertices (e : Crossing) (red : Loop) (a : ℤ) :
    (closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).map (hookTurn.H 1) =
      closedTemplateVertices ⟨e, red, Loop.turn ⟨.R, a⟩⟩ := by
  let green : Loop := ⟨.R, a⟩
  let source : Configuration := ⟨e, red, green⟩
  let target : Configuration := ⟨e, red, green.turn⟩
  change (closedTemplateVertices source).map (hookTurn.H 1) = closedTemplateVertices target
  have hyU : upperFrameY source = upperFrameY target := by
    simp [source, target, upperFrameY, frameSize]
  have hyL : lowerFrameY source = lowerFrameY target := by
    simp [lowerFrameY, hyU]
  have hcross : source.crossing = target.crossing := by rfl
  have hred : redFrame source = redFrame target := by simp [redFrame, hyL, hcross]
  have hblack : blackFrame source = blackFrame target := by simp [blackFrame, hyL, hcross]
  have hleft : hookTurn.H 1 (BraidClosure.mkR3 (-1) (upperFrameY source) 0) =
      BraidClosure.mkR3 (-1) (upperFrameY target) 0 := by
    rw [hookTurn_apply_of_depth (by norm_num [BraidClosure.mkR3, PiLp.toLp_apply])
      (by norm_num [BraidClosure.mkR3, PiLp.toLp_apply]), hyU]
  have hright : hookTurn.H 1 (BraidClosure.mkR3 1 (upperFrameY source) 0) =
      BraidClosure.mkR3 1 (upperFrameY target) 0 := by
    rw [hookTurn_apply_of_depth (by norm_num [BraidClosure.mkR3, PiLp.toLp_apply])
      (by norm_num [BraidClosure.mkR3, PiLp.toLp_apply]), hyU]
  simp only [closedTemplateVertices, List.map_append, List.map_cons, List.map_nil]
  rw [hookTurn_redFrame_fixed, hookTurn_leftColumn_fixed, hleft, hright,
    hookTurn_rightColumn_R, hookTurn_blackFrame_fixed, hookTurn_blueFrame_fixed,
    hred, hblack]

/-- Edgewise affinity of the final Figure S24 homeomorphism.

Source: derived here. -/
def HookAffine (p q : R3) : Prop :=
  ∀ u : ℝ, u ∈ Set.Ico (0 : ℝ) 1 →
    hookTurn.H 1 (AffineMap.lineMap p q u) =
      AffineMap.lineMap (hookTurn.H 1 p) (hookTurn.H 1 q) u

/-- The shear is affine on an edge lying below the twist-box ceiling.

Source: derived here. -/
theorem hookAffine_of_height {p q : R3} (hp : p 1 ≤ 2) (hq : q 1 ≤ 2) :
    HookAffine p q := by
  intro u hu
  have hy : (AffineMap.lineMap p q u) 1 ≤ 2 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  rw [hookTurn_apply_of_height hy, hookTurn_apply_of_height hp,
    hookTurn_apply_of_height hq]

/-- The shear is affine on an edge lying in the central depth slab.

Source: derived here. -/
theorem hookAffine_of_depth {p q : R3}
    (hp₀ : -(3 / 2 : ℝ) ≤ p 2) (hp₁ : p 2 ≤ 3 / 2)
    (hq₀ : -(3 / 2 : ℝ) ≤ q 2) (hq₁ : q 2 ≤ 3 / 2) : HookAffine p q := by
  intro u hu
  have hz₀ : -(3 / 2 : ℝ) ≤ (AffineMap.lineMap p q u) 2 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  have hz₁ : (AffineMap.lineMap p q u) 2 ≤ 3 / 2 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  rw [hookTurn_apply_of_depth hz₀ hz₁, hookTurn_apply_of_depth hp₀ hp₁,
    hookTurn_apply_of_depth hq₀ hq₁]

/-- A path whose vertices all lie below the twist-box ceiling is edgewise affine.

Source: derived here. -/
theorem isChain_hookAffine_of_height {vertices : List R3}
    (h : ∀ p ∈ vertices, p 1 ≤ 2) : vertices.IsChain HookAffine := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact hookAffine_of_height (h _ (List.getElem_mem (by omega)))
    (h _ (List.getElem_mem (by omega)))

/-- A path whose vertices all lie in the central depth slab is edgewise affine.

Source: derived here. -/
theorem isChain_hookAffine_of_depth {vertices : List R3}
    (h : ∀ p ∈ vertices, -(3 / 2 : ℝ) ≤ p 2 ∧ p 2 ≤ 3 / 2) :
    vertices.IsChain HookAffine := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact hookAffine_of_depth (h _ (List.getElem_mem (by omega))).1
    (h _ (List.getElem_mem (by omega))).2 (h _ (List.getElem_mem (by omega))).1
    (h _ (List.getElem_mem (by omega))).2

/-- The Figure S24 shear is affine on a crossing or straight edge in the height interval `[2,3]`
at either deep strand depth.

Source: derived here. -/
theorem hookAffine_zone (x₀ x₁ : ℝ) {z : ℝ} (hz : z = 3 ∨ z = -3) :
    HookAffine (BraidClosure.mkR3 x₀ 2 z) (BraidClosure.mkR3 x₁ 3 z) := by
  rcases hz with rfl | rfl
  all_goals intro u hu
  all_goals rcases hu with ⟨hu₀, hu₁⟩
  all_goals ext i
  all_goals fin_cases i
  all_goals norm_num [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
    hookDisplacement, hookBeta, hookSigma, clamp, BraidClosure.mkR3,
    AffineMap.lineMap_apply_module, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, min_def, max_def]
  all_goals split_ifs
  all_goals simp only [not_le] at *
  all_goals ring_nf at *
  all_goals linarith

/-- Above height three the final shear is a constant translation on either deep leg, hence
affine.

Source: derived here. -/
theorem hookAffine_leg (x : ℝ) {z : ℝ} (hz : z = 3 ∨ z = -3) :
    HookAffine (BraidClosure.mkR3 x 3 z) (BraidClosure.mkR3 x 6 z) := by
  rcases hz with rfl | rfl
  all_goals intro u hu
  all_goals rcases hu with ⟨hu₀, hu₁⟩
  all_goals ext i
  all_goals fin_cases i
  all_goals norm_num [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
    hookDisplacement, hookBeta, hookSigma, clamp, BraidClosure.mkR3,
    AffineMap.lineMap_apply_module, PiLp.toLp_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, min_def, max_def]
  all_goals split_ifs
  all_goals simp only [not_le] at *
  all_goals ring_nf at *
  all_goals linarith

/-- The height cutoff has reached one above the flip zone.

Source: derived here. -/
theorem hookBeta_eq_one {y : ℝ} (h : 3 ≤ y) : hookBeta y = 1 := by
  rw [hookBeta, clamp, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The depth cutoff vanishes in its central slab.

Source: derived here. -/
theorem hookSigma_eq_zero {z : ℝ} (h₀ : -(3 / 2) ≤ z) (h₁ : z ≤ 3 / 2) :
    hookSigma z = 0 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_right (by linarith),
    min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The depth cutoff is constantly minus one on the lower outer slab.

Source: derived here. -/
theorem hookSigma_eq_neg_one {z : ℝ} (h : z ≤ -(5 / 2)) : hookSigma z = -1 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- The depth cutoff is affine on the lower ramp.

Source: derived here. -/
theorem hookSigma_eq_neg_ramp {z : ℝ} (h₀ : -(5 / 2) ≤ z) (h₁ : z ≤ -(3 / 2)) :
    hookSigma z = z + 3 / 2 := by
  rw [hookSigma, clamp, clamp, min_eq_right (by linarith), max_eq_right h₀,
    min_eq_right (by linarith), max_eq_left h₁]
  ring

/-- The depth cutoff is affine on the upper ramp.

Source: derived here. -/
theorem hookSigma_eq_pos_ramp {z : ℝ} (h₀ : 3 / 2 ≤ z) (h₁ : z ≤ 5 / 2) :
    hookSigma z = z - 3 / 2 := by
  rw [hookSigma, clamp, clamp, min_eq_right h₁, max_eq_right (by linarith),
    min_eq_left h₀, max_eq_right (by linarith)]

/-- The depth cutoff is constantly one on the upper outer slab.

Source: derived here. -/
theorem hookSigma_eq_one {z : ℝ} (h : 5 / 2 ≤ z) : hookSigma z = 1 := by
  rw [hookSigma, clamp, clamp, min_eq_left h, max_eq_right (by linarith),
    min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- Once the height cutoff is one, affinity of the depth cutoff along an edge implies affinity of
the whole Figure S24 shear.

Source: derived here. -/
theorem hookAffine_of_sigma_affine {p q : R3} (hp : 3 ≤ p 1) (hq : 3 ≤ q 1)
    (hσ : ∀ u : ℝ, u ∈ Set.Ico (0 : ℝ) 1 →
      hookSigma ((AffineMap.lineMap p q u) 2) =
        AffineMap.lineMap (hookSigma (p 2)) (hookSigma (q 2)) u) : HookAffine p q := by
  intro u hu
  have hy : 3 ≤ (AffineMap.lineMap p q u) 1 := by
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hu.1, hu.2]
  have hβ : hookBeta ((1 - u) * p 1 + u * q 1) = 1 := by
    convert hookBeta_eq_one hy using 1
    simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hσ' : hookSigma ((1 - u) * p 2 + u * q 2) =
      (1 - u) * hookSigma (p 2) + u * hookSigma (q 2) := by
    convert hσ u hu using 1 <;>
      simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ext i
  fin_cases i
  · simp only [hookTurn, TopAmbientIsotopy.horizontalShear, AffineMap.lineMap_apply_module,
      horizontalShearMap, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hookDisplacement, neg_mul, mul_neg, one_mul, Fin.zero_eta, PiLp.toLp_apply,
      Matrix.cons_val_zero, hookBeta_eq_one hp, mul_one, hookBeta_eq_one hq]
    rw [hβ, hσ']
    ring
  · simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      AffineMap.lineMap_apply_module, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  · simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
      AffineMap.lineMap_apply_module, PiLp.toLp_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]

/-- Figure S24 is affine on all six edges of the explicit right cap.

Source: derived here. -/
theorem rightCap_isChain_hookAffine : rightCap.IsChain HookAffine := by
  rw [List.isChain_iff_getElem]
  intro i hi
  norm_num [rightCap] at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_sigma_affine
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · intro u hu
      rcases hu with ⟨hu₀, hu₁⟩
      have hz : (AffineMap.lineMap (-(3 : ℝ)) (-(5 / 2 : ℝ)) u) ≤ -(5 / 2) := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      change hookSigma (AffineMap.lineMap (-(3 : ℝ)) (-(5 / 2 : ℝ)) u) =
        AffineMap.lineMap (hookSigma (-3)) (hookSigma (-(5 / 2))) u
      rw [hookSigma_eq_neg_one hz, hookSigma_eq_neg_one (by norm_num),
        hookSigma_eq_neg_one (by norm_num)]
      simp
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_sigma_affine
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · intro u hu
      rcases hu with ⟨hu₀, hu₁⟩
      have hz₀ : -(5 / 2 : ℝ) ≤
          AffineMap.lineMap (-(5 / 2 : ℝ)) (-(3 / 2 : ℝ)) u := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      have hz₁ : AffineMap.lineMap (-(5 / 2 : ℝ)) (-(3 / 2 : ℝ)) u ≤ -(3 / 2) := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      change hookSigma (AffineMap.lineMap (-(5 / 2 : ℝ)) (-(3 / 2 : ℝ)) u) =
        AffineMap.lineMap (hookSigma (-(5 / 2))) (hookSigma (-(3 / 2))) u
      rw [hookSigma_eq_neg_ramp hz₀ hz₁,
        hookSigma_eq_neg_ramp (by norm_num) (by norm_num),
        hookSigma_eq_neg_ramp (by norm_num) (by norm_num)]
      simp [AffineMap.lineMap_apply_module]
      ring
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_depth <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_depth <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_sigma_affine
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · intro u hu
      rcases hu with ⟨hu₀, hu₁⟩
      have hz₀ : (3 / 2 : ℝ) ≤
          AffineMap.lineMap (3 / 2 : ℝ) (5 / 2 : ℝ) u := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      have hz₁ : AffineMap.lineMap (3 / 2 : ℝ) (5 / 2 : ℝ) u ≤ 5 / 2 := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      change hookSigma (AffineMap.lineMap (3 / 2 : ℝ) (5 / 2 : ℝ) u) =
        AffineMap.lineMap (hookSigma (3 / 2)) (hookSigma (5 / 2)) u
      rw [hookSigma_eq_pos_ramp hz₀ hz₁,
        hookSigma_eq_pos_ramp (by norm_num) (by norm_num),
        hookSigma_eq_pos_ramp (by norm_num) (by norm_num)]
      simp [AffineMap.lineMap_apply_module]
      ring
  · simp only [rightCap, List.getElem_cons_zero, List.getElem_cons_succ]
    apply hookAffine_of_sigma_affine
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · norm_num [BraidClosure.mkR3, PiLp.toLp_apply]
    · intro u hu
      rcases hu with ⟨hu₀, hu₁⟩
      have hz : (5 / 2 : ℝ) ≤ AffineMap.lineMap (5 / 2 : ℝ) 3 u := by
        simp [AffineMap.lineMap_apply_module]
        linarith
      change hookSigma (AffineMap.lineMap (5 / 2 : ℝ) 3 u) =
        AffineMap.lineMap (hookSigma (5 / 2)) (hookSigma 3) u
      rw [hookSigma_eq_one hz, hookSigma_eq_one (by norm_num),
        hookSigma_eq_one (by norm_num)]
      simp

/-- Edgewise affinity is preserved when an edge is traversed backwards.

Source: derived here. -/
theorem HookAffine.symm {p q : R3} (h : HookAffine p q) : HookAffine q p := by
  intro u hu
  by_cases hu₀ : u = 0
  · subst u
    simp [AffineMap.lineMap_apply_module]
  · have huPos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu₀)
    have hv : 1 - u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith⟩
    have hin : AffineMap.lineMap q p u = AffineMap.lineMap p q (1 - u) := by
      ext i
      simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hout : AffineMap.lineMap (hookTurn.H 1 p) (hookTurn.H 1 q) (1 - u) =
        AffineMap.lineMap (hookTurn.H 1 q) (hookTurn.H 1 p) u := by
      ext i
      simp [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hin, h (1 - u) hv, hout]

/-- The reversed right cap remains edgewise affine.

Source: derived here. -/
theorem reverse_rightCap_isChain_hookAffine : rightCap.reverse.IsChain HookAffine := by
  rw [List.isChain_reverse]
  exact rightCap_isChain_hookAffine.imp fun _ _ h => HookAffine.symm h

/-- Either traversal direction chosen for a right-side cap is edgewise affine.

Source: derived here. -/
theorem orientedCap_R_isChain_hookAffine (a : ℤ) :
    (orientedCap ⟨.R, a⟩).IsChain HookAffine := by
  simp only [orientedCap, loopCap]
  split
  · exact rightCap_isChain_hookAffine
  · exact reverse_rightCap_isChain_hookAffine

/-- At even total lane parity, the two right-column legs meet the canonical cap endpoints.

Source: derived here. -/
theorem legTop_R_of_even (a : ℤ) (h : topStep ⟨.R, a⟩ % 2 = 0) :
    legTop ⟨.R, a⟩ false = BraidClosure.mkR3 1 6 (-3) ∧
      legTop ⟨.R, a⟩ true = BraidClosure.mkR3 3 6 3 := by
  let l : Loop := ⟨.R, a⟩
  change topStep l % 2 = 0 at h
  change legTop l false = _ ∧ legTop l true = _
  have hside : l.side = .R := by rfl
  cases hp : boxPositive l
  · have hm : boxSize l % 2 = 0 := by
      simpa [topStep, zoneCrosses, hside, hp] using h
    constructor <;> ext i <;> fin_cases i <;>
      simp [legTop, strandLane, strandDepth, rightLane, h, hm, hp,
        BraidClosure.mkR3, PiLp.toLp_apply]
  · have htop : (boxSize l + 1) % 2 = 0 := by
      simpa [topStep, zoneCrosses, hside, hp] using h
    have hm : boxSize l % 2 = 1 := by
      have hmLt := Nat.mod_lt (boxSize l) (by decide : 0 < 2)
      omega
    constructor <;> ext i <;> fin_cases i <;>
      simp [legTop, strandLane, strandDepth, rightLane, h, hm, hp,
        BraidClosure.mkR3, PiLp.toLp_apply]

/-- At odd total lane parity, the two right-column legs meet the reversed cap endpoints.

Source: derived here. -/
theorem legTop_R_of_odd (a : ℤ) (h : topStep ⟨.R, a⟩ % 2 = 1) :
    legTop ⟨.R, a⟩ false = BraidClosure.mkR3 3 6 3 ∧
      legTop ⟨.R, a⟩ true = BraidClosure.mkR3 1 6 (-3) := by
  let l : Loop := ⟨.R, a⟩
  change topStep l % 2 = 1 at h
  change legTop l false = _ ∧ legTop l true = _
  have hside : l.side = .R := by rfl
  cases hp : boxPositive l
  · have hm : boxSize l % 2 = 1 := by
      simpa [topStep, zoneCrosses, hside, hp] using h
    constructor <;> ext i <;> fin_cases i <;>
      simp [legTop, strandLane, strandDepth, rightLane, h, hm, hp,
        BraidClosure.mkR3, PiLp.toLp_apply]
  · have htop : (boxSize l + 1) % 2 = 1 := by
      simpa [topStep, zoneCrosses, hside, hp] using h
    have hm : boxSize l % 2 = 0 := by
      have hmLt := Nat.mod_lt (boxSize l) (by decide : 0 < 2)
      omega
    constructor <;> ext i <;> fin_cases i <;>
      simp [legTop, strandLane, strandDepth, rightLane, h, hm, hp,
        BraidClosure.mkR3, PiLp.toLp_apply]

/-- The oriented right cap begins at the first tracked leg.

Source: derived here. -/
theorem orientedCap_R_head? (a : ℤ) :
    (orientedCap ⟨.R, a⟩).head? = some (legTop ⟨.R, a⟩ false) := by
  by_cases h : topStep ⟨.R, a⟩ % 2 = 0
  · rw [(legTop_R_of_even a h).1]
    simp [orientedCap, capForward, loopCap, rightCap, h]
  · have hodd : topStep ⟨.R, a⟩ % 2 = 1 := by
      have := Nat.mod_lt (topStep ⟨.R, a⟩) (by decide : 0 < 2)
      omega
    rw [(legTop_R_of_odd a hodd).1]
    simp [orientedCap, capForward, loopCap, rightCap, h]

/-- The oriented right cap ends at the second tracked leg.

Source: derived here. -/
theorem orientedCap_R_getLast? (a : ℤ) :
    (orientedCap ⟨.R, a⟩).getLast? = some (legTop ⟨.R, a⟩ true) := by
  by_cases h : topStep ⟨.R, a⟩ % 2 = 0
  · rw [(legTop_R_of_even a h).2]
    simp [orientedCap, capForward, loopCap, rightCap, h]
  · have hodd : topStep ⟨.R, a⟩ % 2 = 1 := by
      have := Nat.mod_lt (topStep ⟨.R, a⟩) (by decide : 0 < 2)
      omega
    rw [(legTop_R_of_odd a hodd).2]
    simp [orientedCap, capForward, loopCap, rightCap, h]

/-- Every lower-box vertex lies at or below height two.

Source: derived here. -/
theorem columnCore_height {l : Loop} {opposite : Bool} {p : R3}
    (hp : p ∈ columnCore l opposite) : p 1 ≤ 2 := by
  simp only [columnCore, List.mem_append, List.mem_flatMap, List.mem_range] at hp
  rcases hp with hp | ⟨k, hk, hp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
      have hm : (0 : ℝ) ≤ (boxSize l : ℝ) := by positivity
      linarith
    · simp [strandRamp, BraidClosure.mkR3, PiLp.toLp_apply]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [cellCross, BraidClosure.mkR3, PiLp.toLp_apply]
      have hk' : k + 1 ≤ boxSize l := Nat.succ_le_iff.mpr hk
      have : (k : ℝ) + 1 ≤ (boxSize l : ℝ) := by exact_mod_cast hk'
      linarith
    · simp [cellSwap, BraidClosure.mkR3, PiLp.toLp_apply]
      have hk' : k + 1 ≤ boxSize l := Nat.succ_le_iff.mpr hk
      have : (k : ℝ) + 1 ≤ (boxSize l : ℝ) := by exact_mod_cast hk'
      linarith

/-- The lower twist-box path is edgewise affine.

Source: derived here. -/
theorem columnCore_isChain_hookAffine (l : Loop) (opposite : Bool) :
    (columnCore l opposite).IsChain HookAffine :=
  isChain_hookAffine_of_height fun _ hp => columnCore_height hp

/-- Every tracked strand depth is one of the two deep levels.

Source: derived here. -/
theorem strandDepth_cases (l : Loop) (opposite : Bool) (k : ℕ) :
    strandDepth l opposite k = 3 ∨ strandDepth l opposite k = -3 := by
  unfold strandDepth
  split <;> split <;> split <;> simp_all

/-- The last cell swap is the explicit top vertex of a nonempty twist box.

Source: derived here. -/
theorem cellSwap_last (l : Loop) (opposite : Bool) (m : ℕ) (h : boxSize l = m + 1) :
    cellSwap l opposite m = boxTop l opposite := by
  ext i
  fin_cases i <;>
    simp [cellSwap, boxTop, strandLane, strandDepth, h, BraidClosure.mkR3,
      PiLp.toLp_apply];
    ring

/-- The last lower-box vertex is its explicit top endpoint.

Source: derived here. -/
theorem columnCore_getLast? (l : Loop) (opposite : Bool) :
    (columnCore l opposite).getLast? = some (boxTop l opposite) := by
  cases h : boxSize l with
  | zero => simp [columnCore, h, boxTop, strandRamp, strandLane, strandDepth, rightLane]
  | succ m =>
      apply List.getLast?_eq_some_iff.mpr
      refine ⟨[strandBottom l opposite, strandRamp l opposite] ++
        (List.range m).flatMap (fun k => [cellCross l opposite k, cellSwap l opposite k]) ++
        [cellCross l opposite m], ?_⟩
      rw [columnCore, h, List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [cellSwap_last l opposite m h]
      simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Two chains with a shared endpoint may be joined without repeating that endpoint.

Source: derived here. -/
theorem isChain_append_tail {α : Type*} {r : α → α → Prop} {xs ys : List α}
    (hxs : xs.IsChain r) (hys : ys.IsChain r) (hjoin : xs.getLast? = ys.head?) :
    (xs ++ ys.tail).IsChain r := by
  cases ys with
  | nil => simpa using hxs
  | cons y ys =>
      cases ys with
      | nil => simpa using hxs
      | cons z zs =>
          apply hxs.append hys.tail
          intro p hp q hq
          rw [hjoin] at hp
          simp only [List.head?_cons, List.tail_cons, Option.mem_some_iff] at hp hq
          subst p
          subst q
          exact hys.rel

/-- A complete tracked strand is edgewise affine for the Figure S24 shear.

Source: derived here. -/
theorem columnStrand_isChain_hookAffine (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).IsChain HookAffine := by
  let bridge := [boxTop l opposite, zoneTop l opposite, legTop l opposite]
  have hbridge : bridge.IsChain HookAffine := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by
      simp [bridge] at hi
      omega
    rcases hi' with rfl | rfl
    · simpa [bridge, boxTop, zoneTop] using
        hookAffine_zone (strandLane opposite (boxSize l))
          (strandLane opposite (topStep l)) (strandDepth_cases l opposite (boxSize l))
    · simpa [bridge, zoneTop, legTop] using
        hookAffine_leg (strandLane opposite (topStep l))
          (strandDepth_cases l opposite (boxSize l))
  have hjoin : (columnCore l opposite).getLast? = bridge.head? := by
    simpa [bridge] using columnCore_getLast? l opposite
  simpa [columnStrand, bridge] using
    isChain_append_tail (columnCore_isChain_hookAffine l opposite) hbridge hjoin

/-- A complete tracked strand ends at its cap leg.

Source: derived here. -/
theorem columnStrand_getLast? (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).getLast? = some (legTop l opposite) := by
  simp [columnStrand]

/-- Every oriented right cap has its seven canonical vertices.

Source: derived here. -/
theorem orientedCap_R_length (a : ℤ) : (orientedCap ⟨.R, a⟩).length = 7 := by
  simp only [orientedCap]
  split <;> simp [loopCap, rightCap]

/-- The tail of an oriented right cap has the same final endpoint as the cap.

Source: derived here. -/
theorem orientedCap_R_tail_getLast? (a : ℤ) :
    (orientedCap ⟨.R, a⟩).tail.getLast? = some (legTop ⟨.R, a⟩ true) := by
  rw [List.getLast?_tail, orientedCap_R_length]
  norm_num
  exact orientedCap_R_getLast? a

/-- A source-shaped right loop column is edgewise affine for the Figure S24 shear.

Source: derived here. -/
theorem rightColumn_R_isChain_hookAffine (a : ℤ) :
    (rightColumn ⟨.R, a⟩).IsChain HookAffine := by
  let l : Loop := ⟨.R, a⟩
  change (rightColumn l).IsChain HookAffine
  have hcap := orientedCap_R_isChain_hookAffine a
  have hfirst : (columnStrand l false ++ (orientedCap l).tail).IsChain HookAffine := by
    apply isChain_append_tail (columnStrand_isChain_hookAffine l false) hcap
    rw [columnStrand_getLast?]
    simpa [l] using (orientedCap_R_head? a).symm
  have hsecond : (columnStrand l true).reverse.IsChain HookAffine := by
    rw [List.isChain_reverse]
    exact (columnStrand_isChain_hookAffine l true).imp fun _ _ h => HookAffine.symm h
  apply isChain_append_tail hfirst hsecond
  rw [List.head?_reverse]
  calc
    (columnStrand l false ++ (orientedCap l).tail).getLast? =
        (orientedCap l).tail.getLast? := by
          apply List.getLast?_append_of_ne_nil
          intro hnil
          have hlen : (orientedCap l).length = 7 := by
            simpa [l] using orientedCap_R_length a
          have hlen' := congrArg List.length hnil
          simp [List.length_tail, hlen] at hlen'
    _ = some (legTop l true) := by simpa [l] using orientedCap_R_tail_getLast? a
    _ = (columnStrand l true).getLast? := (columnStrand_getLast? l true).symm

/-- A complete tracked strand starts at its lower-frame endpoint.

Source: derived here. -/
theorem columnStrand_head? (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).head? = some (strandBottom l opposite) := by
  simp [columnStrand, columnCore]

/-- Removing the cap endpoint from a reversed tracked strand leaves the lower-frame endpoint
last.

Source: derived here. -/
theorem reverse_columnStrand_tail_getLast? (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).reverse.tail.getLast? = some (strandBottom l opposite) := by
  rw [List.getLast?_tail, List.length_reverse, ite_eq_right]
  · rw [List.getLast?_reverse]
    exact columnStrand_head? l opposite
  · simp [columnStrand, columnCore]

/-- A source-shaped right loop column starts at its first lower-frame endpoint.

Source: derived here. -/
theorem rightColumn_head? (l : Loop) :
    (rightColumn l).head? = some (strandBottom l false) := by
  simp [rightColumn, columnStrand, columnCore]

/-- A source-shaped right loop column ends at its second lower-frame endpoint.

Source: derived here. -/
theorem rightColumn_getLast? (l : Loop) :
    (rightColumn l).getLast? = some (strandBottom l true) := by
  rw [rightColumn, List.getLast?_append_of_ne_nil]
  · exact reverse_columnStrand_tail_getLast? l true
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [columnStrand, columnCore] at hlen

/-- Every shallow left-column vertex lies in the central unit depth slab.

Source: derived here. -/
theorem leftColumn_depth_one {l : Loop} {p : R3} (hp : p ∈ leftColumn l) : |p 2| ≤ 1 := by
  rw [leftColumn, List.mem_reverse] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hdepth := rightColumn_depth hq
  rw [abs_le] at hdepth ⊢
  simp [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply]
  constructor <;> linarith

/-- Every red-frame vertex lies in the central unit depth slab.

Source: derived here. -/
theorem redFrame_depth_one {c : Configuration} {p : R3} (hp : p ∈ redFrame c) : |p 2| ≤ 1 := by
  obtain ⟨e, r, g⟩ := c
  cases e <;>
    simp only [redFrame, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [crossingDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every black-frame vertex lies in the central unit depth slab.

Source: derived here. -/
theorem blackFrame_depth_one {c : Configuration} {p : R3} (hp : p ∈ blackFrame c) : |p 2| ≤ 1 := by
  obtain ⟨e, r, g⟩ := c
  cases e <;>
    simp only [blackFrame, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [crossingDepth, BraidClosure.mkR3, PiLp.toLp_apply]

/-- Every blue-frame vertex has zero depth.

Source: derived here. -/
theorem blueFrame_depth_one {p : R3} (hp : p ∈ blueFrame) : |p 2| ≤ 1 := by
  simp only [blueFrame, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]

/-- The Figure S24 shear is affine along any path in the central unit depth slab.

Source: derived here. -/
theorem isChain_hookAffine_of_depth_one {vertices : List R3}
    (h : ∀ p ∈ vertices, |p 2| ≤ 1) : vertices.IsChain HookAffine := by
  apply isChain_hookAffine_of_depth
  intro p hp
  have hp' := h p hp
  rw [abs_le] at hp'
  constructor <;> linarith

/-- All consecutive edges of a source-shaped template are affine for its green-loop S24 shear.

Source: derived here. -/
theorem closedTemplateVertices_R_isChain_hookAffine
    (e : Crossing) (red : Loop) (a : ℤ) :
    (closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).IsChain HookAffine := by
  let green : Loop := ⟨.R, a⟩
  let c : Configuration := ⟨e, red, green⟩
  let upperLeft := BraidClosure.mkR3 (-1) (upperFrameY c) 0
  let upperRight := BraidClosure.mkR3 1 (upperFrameY c) 0
  let pre := redFrame c ++ leftColumn red ++ [upperLeft, upperRight]
  let post := blackFrame c ++ blueFrame
  have hpreDepth : ∀ p ∈ pre, |p 2| ≤ 1 := by
    intro p hp
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl
    · exact redFrame_depth_one hp
    · exact leftColumn_depth_one hp
    · norm_num [upperLeft, BraidClosure.mkR3, PiLp.toLp_apply]
    · norm_num [upperRight, BraidClosure.mkR3, PiLp.toLp_apply]
  have hpostDepth : ∀ p ∈ post, |p 2| ≤ 1 := by
    intro p hp
    simp only [post, List.mem_append] at hp
    rcases hp with hp | hp
    · exact blackFrame_depth_one hp
    · exact blueFrame_depth_one hp
  have hpre := isChain_hookAffine_of_depth_one hpreDepth
  have hright := rightColumn_R_isChain_hookAffine a
  have hpost := isChain_hookAffine_of_depth_one hpostDepth
  have hfirst : (pre ++ rightColumn green).IsChain HookAffine := by
    apply hpre.append hright
    intro p hp q hq
    have hp' : p = upperRight := by
      simpa [pre] using hp.symm
    have hq' : q = strandBottom green false := by
      rw [rightColumn_head?] at hq
      simpa [green] using hq.symm
    subst p
    subst q
    apply hookAffine_of_depth <;>
      norm_num [upperRight, strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
  have hall : (pre ++ rightColumn green ++ post).IsChain HookAffine := by
    apply hfirst.append hpost
    intro p hp q hq
    have hp' : p = strandBottom green true := by
      rw [List.getLast?_append_of_ne_nil pre] at hp
      · rw [rightColumn_getLast?] at hp
        simpa using hp.symm
      · intro hnil
        have := congrArg List.length hnil
        simp [rightColumn, columnStrand, columnCore] at this
    have hq' : q = BraidClosure.mkR3 3 (lowerFrameY c) 0 := by
      simp [post, blackFrame] at hq
      exact hq.symm
    subst p
    subst q
    apply hookAffine_of_depth <;>
      norm_num [strandBottom, BraidClosure.mkR3, PiLp.toLp_apply]
  simpa [closedTemplateVertices, c, green, pre, post, upperLeft, upperRight,
    List.append_assoc] using hall

/-- The first template vertex is the right endpoint of the red lower frame.

Source: derived here. -/
theorem closedTemplateVertices_head? (c : Configuration) :
    (closedTemplateVertices c).head? =
      some (BraidClosure.mkR3 7 (lowerFrameY c - 3) 0) := by
  simp [closedTemplateVertices, redFrame]

/-- The final template vertex is the right endpoint of the blue closing frame.

Source: derived here. -/
theorem closedTemplateVertices_getLast? (c : Configuration) :
    (closedTemplateVertices c).getLast? = some (BraidClosure.mkR3 7 5 0) := by
  rw [closedTemplateVertices, List.getLast?_append_of_ne_nil]
  · simp [blueFrame]
  · simp [blueFrame]

/-- The closing edge of every source-shaped template is affine for the Figure S24 shear.

Source: derived here. -/
theorem closedTemplateVertices_closing_hookAffine (c : Configuration) :
    ∀ p ∈ (closedTemplateVertices c).getLast?,
      ∀ q ∈ (closedTemplateVertices c).head?, HookAffine p q := by
  intro p hp q hq
  rw [closedTemplateVertices_getLast?] at hp
  rw [closedTemplateVertices_head?] at hq
  simp only [Option.mem_some_iff] at hp hq
  subst p
  subst q
  apply hookAffine_of_depth <;> norm_num [BraidClosure.mkR3, PiLp.toLp_apply]

/-- A chain together with its closing edge controls every cyclic successor edge.

Source: derived here. -/
theorem cyclicEdge_of_isChain {α : Type*} {r : α → α → Prop} {vertices : List α}
    (hchain : vertices.IsChain r)
    (hclose : ∀ p ∈ vertices.getLast?, ∀ q ∈ vertices.head?, r p q)
    (i : Fin vertices.length) : r (vertices.get i) (vertices.get (nextIndex vertices i)) := by
  by_cases hi : i.val + 1 < vertices.length
  · have hnext : nextIndex vertices i = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext
      simp [nextIndex, Nat.mod_eq_of_lt hi]
    rw [hnext, List.get_eq_getElem]
    rw [List.isChain_iff_getElem] at hchain
    exact hchain i.val hi
  · have hlen : 0 < vertices.length := Nat.zero_lt_of_lt i.isLt
    have hilast : i.val = vertices.length - 1 := by omega
    have hiFin : i = ⟨vertices.length - 1, by omega⟩ := Fin.ext hilast
    rw [hiFin]
    have hnext : nextIndex vertices ⟨vertices.length - 1, by omega⟩ = ⟨0, hlen⟩ := by
      apply Fin.ext
      change (vertices.length - 1 + 1) % vertices.length = 0
      have hlast : vertices.length - 1 + 1 = vertices.length := by omega
      rw [hlast, Nat.mod_self]
    rw [hnext]
    apply hclose
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp [List.get_eq_getElem]
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen]
      simp [List.get_eq_getElem]

/-- Every cyclic edge of a right-green template is affine for the Figure S24 shear.

Source: derived here. -/
theorem closedTemplateVertices_R_cyclic_hookAffine
    (e : Crossing) (red : Loop) (a : ℤ)
    (i : Fin (closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).length) :
    HookAffine ((closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).get i)
      ((closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).get
        (nextIndex (closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩) i)) :=
  cyclicEdge_of_isChain (closedTemplateVertices_R_isChain_hookAffine e red a)
    (closedTemplateVertices_closing_hookAffine ⟨e, red, ⟨.R, a⟩⟩) i

/-- On one full period, Figure S24 carries a right-green source template to its left-green turn.

Source: derived here. -/
theorem hookTurn_closedTemplate_plCurve (e : Crossing) (red : Loop) (a : ℤ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ)
      ((closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩).length : ℝ)) :
    hookTurn.H 1 (plCurve (closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩) t) =
      plCurve (closedTemplateVertices ⟨e, red, Loop.turn ⟨.R, a⟩⟩) t := by
  let source := closedTemplateVertices ⟨e, red, ⟨.R, a⟩⟩
  let target := closedTemplateVertices ⟨e, red, Loop.turn ⟨.R, a⟩⟩
  have hmap : source.map (hookTurn.H 1) = target := by
    simpa [source, target] using hookTurn_closedTemplateVertices e red a
  subst target
  change hookTurn.H 1 (plCurve source t) =
    plCurve (closedTemplateVertices ⟨e, red, Loop.turn ⟨.R, a⟩⟩) t
  rw [← hmap]
  have hlen : (source.map (hookTurn.H 1)).length = source.length := by simp
  apply plCurve_map_of_edges source (source.map (hookTurn.H 1)) (hookTurn.H 1) hlen
  · intro i u hu
    have haff : HookAffine (source.get i) (source.get (nextIndex source i)) := by
      simpa [source] using closedTemplateVertices_R_cyclic_hookAffine e red a i
    have hget (j : Fin source.length) :
        (source.map (hookTurn.H 1)).get (Fin.cast hlen.symm j) =
          hookTurn.H 1 (source.get j) := by
      simp
    have hnext : nextIndex (source.map (hookTurn.H 1)) (Fin.cast hlen.symm i) =
        Fin.cast hlen.symm (nextIndex source i) := by
      apply Fin.ext
      simp [nextIndex]
    rw [hget i, hnext, hget (nextIndex source i)]
    exact haff u hu
  · exact ht

/-- Figure S24 carries the entire polygonal image of a right-green template onto its turned
image.

Source: derived here. -/
theorem hookTurn_closedTemplate_image (e : Crossing) (red : Loop) (a : ℤ) :
    hookTurn.H 1 '' (closedTemplate ⟨e, red, ⟨.R, a⟩⟩).image =
      (closedTemplate ⟨e, red, Loop.turn ⟨.R, a⟩⟩).image := by
  let source : Configuration := ⟨e, red, ⟨.R, a⟩⟩
  let target : Configuration := ⟨e, red, Loop.turn ⟨.R, a⟩⟩
  have hlen : (closedTemplateVertices target).length =
      (closedTemplateVertices source).length := by
    have hmap := hookTurn_closedTemplateVertices e red a
    change (closedTemplateVertices source).map (hookTurn.H 1) =
      closedTemplateVertices target at hmap
    rw [← hmap, List.length_map]
  ext p
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htSource : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices source).length : ℝ) := by
      simpa [closedTemplate, source] using ht
    have htTarget : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices target).length : ℝ) := by
      simpa [hlen] using htSource
    refine ⟨t, ?_, ?_⟩
    · simpa [closedTemplate, target] using htTarget
    · change plCurve (closedTemplateVertices target) t =
        hookTurn.H 1 (plCurve (closedTemplateVertices source) t)
      simpa [source, target] using (hookTurn_closedTemplate_plCurve e red a htSource).symm
  · rintro ⟨t, ht, rfl⟩
    have htTarget : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices target).length : ℝ) := by
      simpa [closedTemplate, target] using ht
    have htSource : t ∈ Set.Ico (0 : ℝ) ((closedTemplateVertices source).length : ℝ) := by
      simpa [hlen] using htTarget
    refine ⟨plCurve (closedTemplateVertices source) t, ⟨t, ?_, rfl⟩, ?_⟩
    · simpa [closedTemplate, source] using htSource
    · change hookTurn.H 1 (plCurve (closedTemplateVertices source) t) =
        plCurve (closedTemplateVertices target) t
      simpa [source, target] using hookTurn_closedTemplate_plCurve e red a htSource

/-- Figure S24 is a genuine unoriented ambient isotopy of every right-green source template.

Source: Erica Flapan, Adam He and Helen Wong, “Topological descriptions of protein folding”,
Proc. Natl. Acad. Sci. USA 116 (2019), 9360–9369, DOI: 10.1073/pnas.1808312116, SI Appendix §3,
Proposition 1(2) and Fig. S24, pp. 10–11. The explicit ambient isotopy is derived here. -/
theorem closedTemplate_R_isotopic_turn (e : Crossing) (red : Loop) (a : ℤ) :
    (closedTemplate ⟨e, red, ⟨.R, a⟩⟩).Isotopic
      (closedTemplate ⟨e, red, Loop.turn ⟨.R, a⟩⟩) :=
  ⟨hookTurn, hookTurn_closedTemplate_image e red a⟩

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
