/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Knot.PolygonalArc
public import Domains.Biology.Biophysics.LoopFlippingTemplateRelations

/-!
# Simplicity of arbitrary loop-template columns

This file proves that the explicit arbitrary-length tracked strands, oriented caps, and complete
right columns are simple arcs, uniformly in the integer twist parameter.
-/

@[expose] public section

open MathlibExt.Topology.ConwayKnotShared.KnotTheory

namespace Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily

open TemplateGeometry MathlibExt.Topology.PolygonalArc

private noncomputable def cellPathS (l : Loop) (opposite : Bool) (m : ℕ) : List R3 :=
  (List.range m).flatMap fun k => [cellCross l opposite k, cellSwap l opposite k]

private theorem cellPathS_succ (l : Loop) (opposite : Bool) (m : ℕ) :
    cellPathS l opposite (m + 1) =
      cellPathS l opposite m ++ [cellCross l opposite m, cellSwap l opposite m] := by
  simp [cellPathS, List.range_succ, List.flatMap_append]

private theorem cellPathS_getLast?_succ (l : Loop) (opposite : Bool) (m : ℕ) :
    (cellPathS l opposite (m + 1)).getLast? = some (cellSwap l opposite m) := by
  rw [cellPathS_succ, List.getLast?_append_of_ne_nil]
  all_goals simp

private theorem cellPathS_head?_succ (l : Loop) (opposite : Bool) (m : ℕ) :
    (cellPathS l opposite (m + 1)).head? = some (cellCross l opposite 0) := by
  induction m with
  | zero => simp [cellPathS]
  | succ m ih =>
      rw [show Nat.succ m + 1 = (m + 1) + 1 by omega, cellPathS_succ,
        List.head?_append_of_ne_nil]
      · exact ih
      · intro hnil
        have hlast := cellPathS_getLast?_succ l opposite m
        rw [hnil] at hlast
        simp at hlast

private theorem cellPathS_isChain (l : Loop) (opposite : Bool) {r : R3 → R3 → Prop} (M : ℕ)
    (hcross : ∀ k, k + 1 < M → r (cellSwap l opposite k) (cellCross l opposite (k + 1)))
    (hswap : ∀ k, k < M → r (cellCross l opposite k) (cellSwap l opposite k)) :
    ∀ m, m ≤ M → (cellPathS l opposite m).IsChain r := by
  intro m
  induction m with
  | zero => intro _; simp [cellPathS]
  | succ m ih =>
      intro hm
      rw [cellPathS_succ]
      have hpair : [cellCross l opposite m, cellSwap l opposite m].IsChain r := by
        simpa using hswap m (by omega)
      cases m with
      | zero => simpa [cellPathS] using hpair
      | succ n =>
          apply (ih (by omega)).append hpair
          intro p hp q hq
          rw [cellPathS_getLast?_succ l opposite n] at hp
          simp only [List.head?_cons, Option.mem_some_iff] at hp hq
          subst p
          subst q
          exact hcross n (by omega)

/-- Every edge property of the five strand edge types holds along a complete tracked strand.

Source: derived here. -/
theorem columnStrand_isChain_of_edges (l : Loop) (opposite : Bool) {r : R3 → R3 → Prop}
    (hramp : r (strandBottom l opposite) (strandRamp l opposite))
    (hfirst : 0 < boxSize l → r (strandRamp l opposite) (cellCross l opposite 0))
    (hcross : ∀ k, k + 1 < boxSize l →
      r (cellSwap l opposite k) (cellCross l opposite (k + 1)))
    (hswap : ∀ k, k < boxSize l → r (cellCross l opposite k) (cellSwap l opposite k))
    (hzone : r (boxTop l opposite) (zoneTop l opposite))
    (hleg : r (zoneTop l opposite) (legTop l opposite)) :
    (columnStrand l opposite).IsChain r := by
  have hcore : (columnCore l opposite).IsChain r := by
    change ([strandBottom l opposite, strandRamp l opposite] ++
      cellPathS l opposite (boxSize l)).IsChain r
    have hpre : [strandBottom l opposite, strandRamp l opposite].IsChain r := by
      simpa using hramp
    have hcells := cellPathS_isChain l opposite (boxSize l) hcross hswap (boxSize l) le_rfl
    cases hm : boxSize l with
    | zero => simpa [hm, cellPathS] using hpre
    | succ m =>
        rw [hm] at hcells
        apply hpre.append hcells
        intro p hp q hq
        simp only [List.getLast?_cons, Option.mem_some_iff] at hp
        rw [cellPathS_head?_succ l opposite m] at hq
        simp only [Option.mem_some_iff] at hq hp
        subst p
        subst q
        exact hfirst (by omega)
  let bridge := [boxTop l opposite, zoneTop l opposite, legTop l opposite]
  have hbridge : bridge.IsChain r := by
    simp [bridge, hzone, hleg]
  have hjoin : (columnCore l opposite).getLast? = bridge.head? := by
    simpa [bridge] using columnCore_getLast? l opposite
  simpa [columnStrand, bridge] using isChain_append_tail hcore hbridge hjoin

theorem strandLane_cases (opposite : Bool) (k : ℕ) :
    strandLane opposite k = 1 ∨ strandLane opposite k = 3 := by
  unfold strandLane rightLane
  split <;> cases opposite <;> simp

theorem strandDepth_ne_zero (l : Loop) (opposite : Bool) (k : ℕ) :
    strandDepth l opposite k ≠ 0 := by
  rcases strandDepth_cases l opposite k with h | h <;> rw [h] <;> norm_num

/-- Every tracked strand is strictly height-monotone (via the edge-type induction).

Source: derived here. -/
theorem columnStrand_yStrict (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).IsChain (fun p q => p 1 < q 1) := by
  apply columnStrand_isChain_of_edges
  · simp [strandBottom, strandRamp]
  · intro _
    simp [strandRamp, cellCross]
    norm_num
  · intro k _
    simp [cellSwap, cellCross]
    linarith
  · intro k _
    simp [cellCross, cellSwap]
    norm_num
  · simp [boxTop, zoneTop]
    norm_num
  · simp [zoneTop, legTop]
    norm_num

/-- Off-axis edge property: constant lane away from `x = 2`, or constant nonzero depth.

Source: derived here. -/
def OffAxisEdge (p q : R3) : Prop := (p 0 = q 0 ∧ p 0 ≠ 2) ∨ (p 2 = q 2 ∧ p 2 ≠ 0)

theorem rightLane_ne_two (opposite : Bool) : rightLane opposite ≠ 2 := by
  cases opposite <;> norm_num [rightLane]

theorem strandLane_ne_two (opposite : Bool) (k : ℕ) : strandLane opposite k ≠ 2 := by
  rcases strandLane_cases opposite k with h | h <;> rw [h] <;> norm_num

/-- Every edge of a tracked strand keeps a lane different from two or a nonzero depth.

Source: derived here. -/
theorem columnStrand_offAxis (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).IsChain OffAxisEdge := by
  apply columnStrand_isChain_of_edges
  · left
    simp [strandBottom, strandRamp, rightLane_ne_two]
  · intro _
    right
    simp [strandRamp, cellCross, strandDepth_ne_zero]
  · intro k _
    right
    simp [cellSwap, cellCross, strandDepth_ne_zero]
  · intro k _
    left
    simp [cellCross, cellSwap, strandLane_ne_two]
  · right
    simp [boxTop, zoneTop, strandDepth_ne_zero]
  · right
    simp [zoneTop, legTop, strandDepth_ne_zero]

/-- An edge whose endpoints both have height at most three, or whose depth is constant and
nonzero.

Source: derived here. -/
def FiveEdge (p q : R3) : Prop := (p 1 ≤ 3 ∧ q 1 ≤ 3) ∨ (p 2 = q 2 ∧ p 2 ≠ 0)

theorem columnStrand_fiveEdge (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).IsChain FiveEdge := by
  have hm : (0 : ℝ) ≤ boxSize l := by positivity
  apply columnStrand_isChain_of_edges
  · left
    refine ⟨?_, ?_⟩ <;> simp [strandBottom, strandRamp] <;> linarith
  · intro _
    left
    constructor
    · simp [strandRamp]
      linarith
    · simp [cellCross]
  · intro k hk
    left
    have : (k : ℝ) + 2 ≤ boxSize l := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> simp [cellSwap, cellCross] <;> linarith
  · intro k hk
    left
    have : (k : ℝ) + 1 ≤ boxSize l := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> simp [cellCross, cellSwap] <;> linarith
  · left
    simp [boxTop, zoneTop]
    norm_num
  · right
    simp [zoneTop, legTop, strandDepth_ne_zero]

/-- Half-turn of a right loop column about its vertical axis `x = 2, z = 0`.

Source: derived here. -/
noncomputable def laneSwap (p : R3) : R3 := BraidClosure.mkR3 (4 - p 0) (p 1) (-p 2)

@[simp] theorem laneSwap_mkR3 (x y z : ℝ) :
    laneSwap (BraidClosure.mkR3 x y z) = BraidClosure.mkR3 (4 - x) y (-z) := by
  simp [laneSwap]

theorem laneSwap_lineMap (p q : R3) (u : ℝ) :
    laneSwap (AffineMap.lineMap p q u) = AffineMap.lineMap (laneSwap p) (laneSwap q) u := by
  ext i
  fin_cases i <;>
    simp [laneSwap, BraidClosure.mkR3, PiLp.toLp_apply, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem rightLane_true : rightLane true = 4 - rightLane false := by norm_num [rightLane]

theorem strandLane_true (k : ℕ) : strandLane true k = 4 - strandLane false k := by
  unfold strandLane rightLane
  split <;> norm_num

theorem strandDepth_true (l : Loop) (k : ℕ) :
    strandDepth l true k = -strandDepth l false k := by
  simp [strandDepth]

/-- The second tracked strand is the axial half-turn of the first.

Source: derived here. -/
theorem columnStrand_true (l : Loop) :
    columnStrand l true = (columnStrand l false).map laneSwap := by
  simp [columnStrand, columnCore, List.map_flatMap, strandBottom, strandRamp, cellCross,
    cellSwap, zoneTop, legTop, strandLane_true, strandDepth_true, rightLane_true]

theorem columnStrand_isArc (l : Loop) (opposite : Bool) : IsArc (columnStrand l opposite) :=
  isArc_of_strictMono (fun p => p 1) (coord_lineMap 1) (columnStrand_yStrict l opposite)

theorem columnStrand_height {l : Loop} {opposite : Bool} {p : R3}
    (hp : p ∈ columnStrand l opposite) : p 1 ≤ 6 := by
  simp only [columnStrand, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl
  · linarith [columnCore_height hp]
  · simp [zoneTop]
    norm_num
  · simp [legTop]

theorem columnStrand_length (l : Loop) (opposite : Bool) :
    (columnStrand l opposite).length = 2 * boxSize l + 4 := by
  simp [columnStrand, columnCore]
  ring

theorem columnStrand_getLast (l : Loop) (opposite : Bool) :
    (columnStrand l opposite)[(columnStrand l opposite).length - 1]'(by
      simp [columnStrand_length]) = legTop l opposite := by
  have h := columnStrand_getLast? l opposite
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [columnStrand_length])] at h
  exact Option.some.inj h

theorem columnStrand_getElem_zero (l : Loop) (opposite : Bool) :
    (columnStrand l opposite)[0]'(by simp [columnStrand_length]) =
      strandBottom l opposite := by
  simp [columnStrand, columnCore]

theorem rightCap_zStrict : rightCap.IsChain (fun p q => p 2 < q 2) := by
  simp [rightCap]
  norm_num

private theorem hookTurn_apply_one (p : R3) : (hookTurn.H 1 p) 1 = p 1 := by
  simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap, PiLp.toLp_apply]

private theorem hookTurn_apply_two (p : R3) : (hookTurn.H 1 p) 2 = p 2 := by
  simp [hookTurn, TopAmbientIsotopy.horizontalShear, horizontalShearMap, PiLp.toLp_apply]

theorem leftCap_zStrict : leftCap.IsChain (fun p q => p 2 < q 2) := by
  rw [leftCap, List.isChain_map]
  simpa only [hookTurn_apply_two] using rightCap_zStrict

theorem rightCap_height {p : R3} (hp : p ∈ rightCap) : 6 ≤ p 1 := by
  simp only [rightCap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem leftCap_height {p : R3} (hp : p ∈ leftCap) : 6 ≤ p 1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [hookTurn_apply_one]
  exact rightCap_height hq

theorem orientedCap_isArc (l : Loop) : IsArc (orientedCap l) := by
  have hR := isArc_of_strictMono (fun p : R3 => p 2) (coord_lineMap 2) rightCap_zStrict
  have hL := isArc_of_strictMono (fun p : R3 => p 2) (coord_lineMap 2) leftCap_zStrict
  obtain ⟨s, a⟩ := l
  unfold orientedCap
  cases s <;> split
  · exact hR
  · exact hR.reverse
  · exact hL
  · exact hL.reverse

theorem orientedCap_height {l : Loop} {p : R3} (hp : p ∈ orientedCap l) : 6 ≤ p 1 := by
  obtain ⟨s, a⟩ := l
  unfold orientedCap at hp
  cases s <;> split at hp
  · exact rightCap_height hp
  · exact rightCap_height (List.mem_reverse.mp hp)
  · exact leftCap_height hp
  · exact leftCap_height (List.mem_reverse.mp hp)

theorem orientedCap_length (l : Loop) : (orientedCap l).length = 7 := by
  obtain ⟨s, a⟩ := l
  unfold orientedCap
  cases s <;> split <;> simp [loopCap, rightCap, leftCap]

theorem orientedCap_head? (l : Loop) : (orientedCap l).head? = some (legTop l false) := by
  obtain ⟨s, a⟩ := l
  cases s
  · exact orientedCap_R_head? a
  · have h1 := hookTurn_orientedCap (a + 1)
    have h2 := hookTurn_legTop_R (a + 1) false
    have ht : Loop.turn ⟨.R, a + 1⟩ = ⟨.L, a⟩ := by simp [Loop.turn]
    rw [ht] at h1 h2
    rw [← h1, List.head?_map, orientedCap_R_head?, ← h2]
    rfl

theorem orientedCap_getLast? (l : Loop) :
    (orientedCap l).getLast? = some (legTop l true) := by
  obtain ⟨s, a⟩ := l
  cases s
  · exact orientedCap_R_getLast? a
  · have h1 := hookTurn_orientedCap (a + 1)
    have h2 := hookTurn_legTop_R (a + 1) true
    have ht : Loop.turn ⟨.R, a + 1⟩ = ⟨.L, a⟩ := by simp [Loop.turn]
    rw [ht] at h1 h2
    rw [← h1, List.getLast?_map, orientedCap_R_getLast?, ← h2]
    rfl

theorem orientedCap_getElem_zero (l : Loop) :
    (orientedCap l)[0]'(by simp [orientedCap_length]) = legTop l false := by
  have h := orientedCap_head? l
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [orientedCap_length])] at h
  exact Option.some.inj h

theorem orientedCap_getElem_six (l : Loop) :
    (orientedCap l)[6]'(by simp [orientedCap_length]) = legTop l true := by
  have h := orientedCap_getLast? l
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [orientedCap_length])] at h
  have h' := Option.some.inj h
  rw [← h']
  exact _root_.getElem_congr_idx (by simp [orientedCap_length])

/-- The two tracked strands of a right column never meet.

Source: derived here. -/
theorem columnStrand_disjoint {l : Loop} {p : R3} (hf : p ∈ pathSet (columnStrand l false))
    (ht : p ∈ pathSet (columnStrand l true)) : False := by
  rw [columnStrand_true] at ht
  obtain ⟨q, hq, rfl⟩ := mem_pathSet_map laneSwap_lineMap ht
  have hsame : laneSwap q = q :=
    eq_of_strictMono (fun p : R3 => p 1) (coord_lineMap 1) (columnStrand_yStrict l false)
      hf hq (by simp [laneSwap])
  have h0 : q 0 = 2 := by
    have := congrArg (fun r : R3 => r 0) hsame
    simp [laneSwap] at this
    linarith
  have h2 : q 2 = 0 := by
    have := congrArg (fun r : R3 => r 2) hsame
    simp [laneSwap] at this
    linarith
  have hoff : q 0 ≠ 2 ∨ q 2 ≠ 0 := by
    apply pathSet_of_isChain (columnStrand_offAxis l false) _ hq
    intro a b hab u hu
    rcases hab with ⟨hx, hx2⟩ | ⟨hz, hz0⟩
    · left
      rw [coord_lineMap, ← hx]
      intro h
      apply hx2
      linarith
    · right
      rw [coord_lineMap, ← hz]
      intro h
      apply hz0
      linarith
  rcases hoff with h | h
  · exact h h0
  · exact h h2

/-- Every source-shaped right column is a simple arc.

Source: derived here. -/
theorem rightColumn_isArc (l : Loop) : IsArc (rightColumn l) := by
  have hSlen := columnStrand_length l false
  have hTlen0 := columnStrand_length l true
  have hClen := orientedCap_length l
  have hS := columnStrand_isArc l false
  have hC := orientedCap_isArc l
  have hT := (columnStrand_isArc l true).reverse
  have hSC : (columnStrand l false)[(columnStrand l false).length - 1]'(by omega) =
      (orientedCap l)[0]'(by omega) := by
    rw [columnStrand_getLast, orientedCap_getElem_zero]
  have hSCarc : IsArc (columnStrand l false ++ (orientedCap l).tail) := by
    apply hS.append_tail hC (by omega) (by omega) hSC
    intro p hpS hpC
    have hy1 : p 1 ≤ 6 :=
      ge_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1) (fun q hq => columnStrand_height hq)
        hpS
    have hy2 : 6 ≤ p 1 :=
      le_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1) (fun q hq => orientedCap_height hq)
        hpC
    rw [← hSC]
    apply eq_of_strictMono (fun p : R3 => p 1) (coord_lineMap 1)
      (columnStrand_yStrict l false) hpS (getLast_mem_pathSet (by omega))
    rw [columnStrand_getLast]
    simp [legTop]
    linarith
  have hlen1 : (columnStrand l false ++ (orientedCap l).tail).length =
      2 * boxSize l + 10 := by
    simp [hSlen, hClen]
  have hjoin2 : (columnStrand l false ++ (orientedCap l).tail)[
      (columnStrand l false ++ (orientedCap l).tail).length - 1]'(by omega) =
      ((columnStrand l true).reverse)[0]'(by simp [hTlen0]) := by
    rw [List.getElem_append_right (by simp [hSlen, hClen]), List.getElem_tail,
      List.getElem_reverse]
    rw [_root_.getElem_congr_idx (show (columnStrand l false ++ (orientedCap l).tail).length - 1 -
        (columnStrand l false).length + 1 = 6 by simp [hSlen, hClen]),
      orientedCap_getElem_six]
    rw [_root_.getElem_congr_idx (show (columnStrand l true).length - 1 - 0 =
        (columnStrand l true).length - 1 by omega), columnStrand_getLast]
  change IsArc (columnStrand l false ++ (orientedCap l).tail ++
    (columnStrand l true).reverse.tail)
  apply hSCarc.append_tail hT (by omega) (by simp; omega) hjoin2
  intro p hp hpT
  have hpT' := mem_pathSet_reverse hpT
  rcases pathSet_append_tail (by omega) (by omega) hSC hp with hpS | hpC
  · exact (columnStrand_disjoint hpS hpT').elim
  · have hy1 : p 1 ≤ 6 :=
      ge_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1) (fun q hq => columnStrand_height hq)
        hpT'
    have hy2 : 6 ≤ p 1 :=
      le_on_pathSet (fun p : R3 => p 1) (coord_lineMap 1) (fun q hq => orientedCap_height hq)
        hpC
    have h0 : ((columnStrand l true).reverse)[0]'(by simp; omega) = legTop l true := by
      rw [List.getElem_reverse]
      rw [_root_.getElem_congr_idx (show (columnStrand l true).length - 1 - 0 =
          (columnStrand l true).length - 1 by omega), columnStrand_getLast]
    rw [h0, ← columnStrand_getLast l true]
    apply eq_of_strictMono (fun p : R3 => p 1) (coord_lineMap 1)
      (columnStrand_yStrict l true) hpT' (getLast_mem_pathSet (by omega))
    rw [columnStrand_getLast]
    simp [legTop]
    linarith

end Domains.Biology.Biophysics.LoopFlippingSymmetries.TemplateFamily
