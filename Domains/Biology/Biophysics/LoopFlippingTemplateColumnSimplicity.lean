/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.LoopFlippingTemplateRightColumnSimplicity

/-!
# Bounding geometry of the two arbitrary loop-template columns

This file transfers right-column simplicity to the shallow reversed left column and proves the
coordinate bounds used to separate both columns from the six closing-frame arcs.
-/

@[expose] public section

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open TemplateGeometry MathlibExt.Topology.PolygonalArc

/-- Closed points of a right column lie on its first strand, its cap, or its second strand.

Source: derived here. -/
theorem rightColumn_pathSet_cases {l : Loop} {p : R3} (hp : p ∈ pathSet (rightColumn l)) :
    p ∈ pathSet (columnStrand l false) ∨ p ∈ pathSet (orientedCap l) ∨
      p ∈ pathSet (columnStrand l true) := by
  have hSlen := columnStrand_length l false
  have hTlen := columnStrand_length l true
  have hClen := orientedCap_length l
  have hSC : (columnStrand l false)[(columnStrand l false).length - 1]'(by omega) =
      (orientedCap l)[0]'(by omega) := by
    rw [columnStrand_getLast, orientedCap_getElem_zero]
  have hjoin2 : (columnStrand l false ++ (orientedCap l).tail)[
      (columnStrand l false ++ (orientedCap l).tail).length - 1]'(by simp; omega) =
      ((columnStrand l true).reverse)[0]'(by simp [hTlen]) := by
    rw [List.getElem_append_right (by simp [hSlen, hClen]), List.getElem_tail,
      List.getElem_reverse]
    rw [_root_.getElem_congr_idx (show (columnStrand l false ++ (orientedCap l).tail).length - 1 -
        (columnStrand l false).length + 1 = 6 by simp [hSlen, hClen]),
      orientedCap_getElem_six]
    rw [_root_.getElem_congr_idx (show (columnStrand l true).length - 1 - 0 =
        (columnStrand l true).length - 1 by omega), columnStrand_getLast]
  change p ∈ pathSet (columnStrand l false ++ (orientedCap l).tail ++
    (columnStrand l true).reverse.tail) at hp
  rcases pathSet_append_tail (by simp; omega) (by simp [hTlen]) hjoin2 hp with hp | hp
  · rcases pathSet_append_tail (by omega) (by omega) hSC hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (mem_pathSet_reverse hp))

theorem columnStrand_x_bounds {l : Loop} {opposite : Bool} {p : R3}
    (hp : p ∈ columnStrand l opposite) : 1 ≤ p 0 ∧ p 0 ≤ 3 := by
  have lane (k : ℕ) : 1 ≤ strandLane opposite k ∧ strandLane opposite k ≤ 3 := by
    rcases strandLane_cases opposite k with h | h <;> rw [h] <;> norm_num
  have rlane : 1 ≤ rightLane opposite ∧ rightLane opposite ≤ 3 := by
    cases opposite <;> norm_num [rightLane]
  simp only [columnStrand, columnCore, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_range, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl) | ⟨k, _, rfl | rfl⟩) | rfl | rfl
  · simpa [strandBottom] using rlane
  · simpa [strandRamp] using rlane
  · simpa [cellCross] using lane (k + 1)
  · simpa [cellSwap] using lane (k + 1)
  · simpa [zoneTop] using lane (topStep l)
  · simpa [legTop] using lane (topStep l)

theorem orientedCap_x_bounds {l : Loop} {p : R3} (hp : p ∈ orientedCap l) :
    1 ≤ p 0 ∧ p 0 ≤ 3 := by
  have hR {q : R3} (hq : q ∈ rightCap) : 1 ≤ q 0 ∧ q 0 ≤ 3 := by
    simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hL {q : R3} (hq : q ∈ leftCap) : 1 ≤ q 0 ∧ q 0 ≤ 3 := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap,
        hookDisplacement, hookBeta, hookSigma, clamp, BraidClosure.mkR3, PiLp.toLp_apply]
  obtain ⟨s, a⟩ := l
  unfold orientedCap at hp
  cases s <;> split at hp
  · exact hR hp
  · exact hR (List.mem_reverse.mp hp)
  · exact hL hp
  · exact hL (List.mem_reverse.mp hp)

/-- Bounding box of every right-column point.

Source: derived here. -/
theorem rightColumn_box {l : Loop} {p : R3} (hp : p ∈ pathSet (rightColumn l)) :
    1 ≤ p 0 ∧ p 0 ≤ 3 ∧ 1 - 2 * (boxSize l : ℝ) ≤ p 1 ∧ -3 ≤ p 2 ∧ p 2 ≤ 3 := by
  have hv : ∀ q ∈ rightColumn l, 1 ≤ q 0 ∧ q 0 ≤ 3 := by
    intro q hq
    simp only [rightColumn, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact columnStrand_x_bounds hq
    · exact orientedCap_x_bounds (List.mem_of_mem_tail hq)
    · exact columnStrand_x_bounds (List.mem_reverse.mp (List.mem_of_mem_tail hq))
  refine ⟨le_on_pathSet (fun q : R3 => q 0) (coord_lineMap 0) (fun q hq => (hv q hq).1) hp,
    ge_on_pathSet (fun q : R3 => q 0) (coord_lineMap 0) (fun q hq => (hv q hq).2) hp,
    le_on_pathSet (fun q : R3 => q 1) (coord_lineMap 1) (fun q hq => rightColumn_y_lower hq) hp,
    le_on_pathSet (fun q : R3 => q 2) (coord_lineMap 2)
      (fun q hq => (abs_le.mp (rightColumn_depth hq)).1) hp,
    ge_on_pathSet (fun q : R3 => q 2) (coord_lineMap 2)
      (fun q hq => (abs_le.mp (rightColumn_depth hq)).2) hp⟩

/-- The only right-column points at the bottom height are the two frame endpoints.

Source: derived here. -/
theorem rightColumn_bottom {l : Loop} {p : R3} (hp : p ∈ pathSet (rightColumn l))
    (hy : p 1 = 1 - 2 * (boxSize l : ℝ)) :
    p = strandBottom l false ∨ p = strandBottom l true := by
  have hm : (0 : ℝ) ≤ boxSize l := by positivity
  have bottom (opposite : Bool) (hq : p ∈ pathSet (columnStrand l opposite)) :
      p = strandBottom l opposite := by
    rw [← columnStrand_getElem_zero l opposite]
    apply eq_of_strictMono (fun p : R3 => p 1) (coord_lineMap 1)
      (columnStrand_yStrict l opposite) hq
      (getElem_zero_mem_pathSet (by simp [columnStrand_length]))
    rw [columnStrand_getElem_zero]
    simp [strandBottom, hy]
  rcases rightColumn_pathSet_cases hp with hq | hq | hq
  · exact Or.inl (bottom false hq)
  · have := le_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1)
      (fun q hq => orientedCap_height hq) hq
    simp only at this
    linarith
  · exact Or.inr (bottom true hq)

/-- No right-column point at height five lies in the zero-depth plane of the blue arc.

Source: derived here. -/
theorem rightColumn_five {l : Loop} {p : R3} (hp : p ∈ pathSet (rightColumn l))
    (hy : p 1 = 5) : p 2 ≠ 0 := by
  have strand (opposite : Bool) (hq : p ∈ pathSet (columnStrand l opposite)) : p 2 ≠ 0 := by
    have key : p 1 = 5 → p 2 ≠ 0 := by
      apply pathSet_of_isChain (columnStrand_fiveEdge l opposite) _ hq
      intro a b hab u hu
      rcases hab with ⟨ha, hb⟩ | ⟨hz, hz0⟩
      · intro h5
        rw [coord_lineMap] at h5
        nlinarith [hu.1, hu.2]
      · intro _
        rw [coord_lineMap, ← hz]
        intro h
        apply hz0
        linarith
    exact key hy
  rcases rightColumn_pathSet_cases hp with hq | hq | hq
  · exact strand false hq
  · have := le_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1)
      (fun q hq => orientedCap_height hq) hq
    simp only at this
    linarith
  · exact strand true hq

/-- Formula for the shallow half-turn used to construct the left column from the right column.

Source: derived here. -/
theorem halfTurn_scaleDepth_apply (p : R3) :
    halfTurn (scaleDepth (1 / 3) p) = BraidClosure.mkR3 (-p 0) (p 1) (-(1 / 3 * p 2)) := by
  simp [halfTurn, scaleDepth]

theorem leftMap_lineMap (p q : R3) (u : ℝ) :
    (halfTurn ∘ scaleDepth (1 / 3)) (AffineMap.lineMap p q u) =
      AffineMap.lineMap ((halfTurn ∘ scaleDepth (1 / 3)) p)
        ((halfTurn ∘ scaleDepth (1 / 3)) q) u := by
  ext i
  fin_cases i <;>
    simp [halfTurn, scaleDepth, BraidClosure.mkR3, PiLp.toLp_apply,
      AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem leftMap_injective : Function.Injective (halfTurn ∘ scaleDepth (1 / 3)) := by
  intro p q h
  have h0 := congrArg (fun r : R3 => r 0) h
  have h1 := congrArg (fun r : R3 => r 1) h
  have h2 := congrArg (fun r : R3 => r 2) h
  simp [halfTurn, scaleDepth] at h0 h1 h2
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Every shallow left column is a simple arc: reversal and an injective affine image of the
right-column arc, with no half-open endpoint transfer.

Source: derived here. -/
theorem leftColumn_isArc (l : Loop) : IsArc (leftColumn l) :=
  ((rightColumn_isArc l).map leftMap_injective leftMap_lineMap).reverse

theorem leftColumn_pathSet {l : Loop} {p : R3} (hp : p ∈ pathSet (leftColumn l)) :
    ∃ q ∈ pathSet (rightColumn l), p = BraidClosure.mkR3 (-q 0) (q 1) (-(1 / 3 * q 2)) := by
  obtain ⟨q, hq, rfl⟩ := mem_pathSet_map leftMap_lineMap (mem_pathSet_reverse hp)
  exact ⟨q, hq, halfTurn_scaleDepth_apply q⟩

theorem leftColumn_box {l : Loop} {p : R3} (hp : p ∈ pathSet (leftColumn l)) :
    -3 ≤ p 0 ∧ p 0 ≤ -1 ∧ 1 - 2 * (boxSize l : ℝ) ≤ p 1 ∧ -1 ≤ p 2 ∧ p 2 ≤ 1 := by
  obtain ⟨q, hq, rfl⟩ := leftColumn_pathSet hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := rightColumn_box hq
  simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
  refine ⟨by linarith, by linarith, h3, by linarith, by linarith⟩

theorem leftColumn_bottom {l : Loop} {p : R3} (hp : p ∈ pathSet (leftColumn l))
    (hy : p 1 = 1 - 2 * (boxSize l : ℝ)) :
    p = BraidClosure.mkR3 (-1) (1 - 2 * (boxSize l : ℝ)) 0 ∨
      p = BraidClosure.mkR3 (-3) (1 - 2 * (boxSize l : ℝ)) 0 := by
  obtain ⟨q, hq, rfl⟩ := leftColumn_pathSet hp
  simp only [mkR3_apply_one] at hy
  rcases rightColumn_bottom hq hy with rfl | rfl
  · left
    simp [strandBottom, rightLane]
  · right
    simp [strandBottom, rightLane]

theorem leftColumn_five {l : Loop} {p : R3} (hp : p ∈ pathSet (leftColumn l))
    (hy : p 1 = 5) : p 2 ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := leftColumn_pathSet hp
  simp only [mkR3_apply_one, mkR3_apply_two] at hy ⊢
  have := rightColumn_five hq hy
  intro h
  apply this
  linarith

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
