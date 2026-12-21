/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.TopologicalThrackleDrawing

open Set
open MathlibExt.Geometry

variable {V : Type*} {G : SimpleGraph V} {D : TopologicalPlaneDrawing G}

/-- For a finite graph with no distinct edge pair, the condition is vacuous. -/
example [Finite V] [Subsingleton G.edgeSet] : D.IsTopologicalThrackle := by
  refine ⟨inferInstance, ?_⟩
  intro e f hef
  exact (hef (Subsingleton.elim e f)).elim

/-- Two meetings of distinct edges must be at the same point. -/
example (h : D.IsTopologicalThrackle) {e f : G.edgeSet} (hef : e ≠ f)
    {p q : ℝ × ℝ} (hp : p ∈ D.trace e ∩ D.trace f) (hq : q ∈ D.trace e ∩ D.trace f) :
    p = q := by
  obtain ⟨r, hrs, _⟩ := h.2 hef
  rw [hrs, mem_singleton_iff] at hp hq
  exact hp.trans hq.symm

/-- A meeting at a point not representing a graph vertex requires a proper crossing. -/
example (h : D.IsTopologicalThrackle) {e f : G.edgeSet} (hef : e ≠ f)
    {p : ℝ × ℝ} (hp : p ∈ D.trace e ∩ D.trace f) (hvertex : ∀ v, p ≠ D.vertex v) :
    p ∈ D.interiorTrace e ∧ p ∈ D.interiorTrace f ∧ D.HasLocalAxes false e f p := by
  obtain ⟨r, hrs, hcases⟩ := h.2 hef
  rw [hrs, mem_singleton_iff] at hp
  subst r
  rcases hcases with ⟨⟨v, _, _, hv⟩, _⟩ | hcross
  · exact (hvertex v hv).elim
  · exact hcross

/-- At a graph vertex the meeting must instead have the common-endpoint chart. -/
example (h : D.IsTopologicalThrackle) {e f : G.edgeSet} (hef : e ≠ f) (v : V)
    (hp : D.vertex v ∈ D.trace e ∩ D.trace f) :
    D.IsCommonEndpoint e f (D.vertex v) ∧ D.HasLocalAxes true e f (D.vertex v) := by
  obtain ⟨r, hrs, hcases⟩ := h.2 hef
  rw [hrs, mem_singleton_iff] at hp
  subst r
  rcases hcases with hend | ⟨⟨t, ht, he⟩, _⟩
  · exact hend
  · exact (D.arc_avoids_vertices e t ht v he).elim

/-! ### A right-angle drawing of a two-edge path -/

/-- The two edges from `0` to `1` and `2`. -/
private def pathGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)

/-- The edge from the origin to `(1, 0)`. -/
private def horizontal : pathGraph.edgeSet :=
  ⟨Sym2.mk 0 1, by simp [pathGraph]⟩

/-- The edge from the origin to `(0, 1)`. -/
private def vertical : pathGraph.edgeSet :=
  ⟨Sym2.mk 0 2, by simp [pathGraph]⟩

private theorem horizontal_ne_vertical : horizontal ≠ vertical := by
  intro h
  have he := congrArg Subtype.val h
  change Sym2.mk (0 : Fin 3) 1 = Sym2.mk 0 2 at he
  exact (by decide : Sym2.mk (0 : Fin 3) 1 ≠ Sym2.mk 0 2) he

private theorem path_edge_cases (e : pathGraph.edgeSet) : e = horizontal ∨ e = vertical := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have hadj : pathGraph.Adj u v := he
  change u ≠ v ∧ ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))) at hadj
  rcases hadj.2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)
  · exact Or.inl (Subtype.ext Sym2.eq_swap)
  · exact Or.inr (Subtype.ext Sym2.eq_swap)

/-- The path's three vertex positions. -/
private def pathPoint (v : Fin 3) : ℝ × ℝ :=
  if v = 0 then (0, 0) else if v = 1 then (1, 0) else (0, 1)

/-- The path's first edge parametrization. -/
private def xArc : C(Icc (0 : ℝ) 1, ℝ × ℝ) :=
  ⟨fun t ↦ (t.val, 0), continuous_subtype_val.prodMk continuous_const⟩

/-- The path's second edge parametrization. -/
private def yArc : C(Icc (0 : ℝ) 1, ℝ × ℝ) :=
  ⟨fun t ↦ (0, t.val), continuous_const.prodMk continuous_subtype_val⟩

/-- Use the corresponding coordinate segment for each of the two edges. -/
private noncomputable def pathArc (e : pathGraph.edgeSet) : C(Icc (0 : ℝ) 1, ℝ × ℝ) := by
  classical
  exact if e = horizontal then xArc else yArc

@[simp] private theorem pathArc_horizontal : pathArc horizontal = xArc := by
  classical
  simp [pathArc]

@[simp] private theorem pathArc_vertical : pathArc vertical = yArc := by
  classical
  simp [pathArc, Ne.symm horizontal_ne_vertical]

/-- The path drawn along the positive coordinate segments. -/
private noncomputable def rightAngleDrawing : TopologicalPlaneDrawing pathGraph where
  vertex := pathPoint
  vertex_injective := by
    intro u v h
    fin_cases u <;> fin_cases v <;> norm_num [pathPoint] at h <;> rfl
  arc := pathArc
  arc_injective := by
    intro e t s he
    rcases path_edge_cases e with rfl | rfl
    · rw [pathArc_horizontal] at he
      exact Subtype.ext (congrArg Prod.fst he)
    · rw [pathArc_vertical] at he
      exact Subtype.ext (congrArg Prod.snd he)
  arc_endpoints := by
    intro e
    rcases path_edge_cases e with rfl | rfl
    · refine ⟨0, 1, rfl, ?_, ?_⟩ <;> norm_num [xArc, pathPoint]
    · refine ⟨0, 2, rfl, ?_, ?_⟩ <;> norm_num [yArc, pathPoint]
  arc_avoids_vertices := by
    intro e t ht v h
    rcases path_edge_cases e with rfl | rfl
    · rw [pathArc_horizontal] at h
      have hx := congrArg Prod.fst h
      change (t : ℝ) = (pathPoint v).1 at hx
      fin_cases v <;> norm_num [pathPoint] at hx <;> linarith [ht.1, ht.2]
    · rw [pathArc_vertical] at h
      have hy := congrArg Prod.snd h
      change (t : ℝ) = (pathPoint v).2 at hy
      fin_cases v <;> norm_num [pathPoint] at hy <;> linarith [ht.1, ht.2]

private theorem mem_horizontal_trace (p : ℝ × ℝ) :
    p ∈ rightAngleDrawing.trace horizontal ↔ p.2 = 0 ∧ p.1 ∈ Icc (0 : ℝ) 1 := by
  change (∃ t, pathArc horizontal t = p) ↔ _
  rw [pathArc_horizontal]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, t.property⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨p.1, hp⟩, Prod.ext rfl h.symm⟩

private theorem mem_vertical_trace (p : ℝ × ℝ) :
    p ∈ rightAngleDrawing.trace vertical ↔ p.1 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  change (∃ t, pathArc vertical t = p) ↔ _
  rw [pathArc_vertical]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, t.property⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨p.2, hp⟩, Prod.ext h.symm rfl⟩

private theorem trace_inter :
    rightAngleDrawing.trace horizontal ∩ rightAngleDrawing.trace vertical = {(0, 0)} := by
  ext p
  rw [mem_inter_iff, mem_horizontal_trace, mem_vertical_trace, mem_singleton_iff]
  refine ⟨fun h ↦ Prod.ext h.2.1 h.1.1, ?_⟩
  rintro rfl
  norm_num

/-- The open square used as the neighborhood in both charts at the origin. -/
private def window : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

private theorem origin_in_window : ((0, 0) : ℝ × ℝ) ∈ window := by
  norm_num [window]

/-- Coordinate swap is a self-homeomorphism of the open square. -/
private def windowSwap : window ≃ₜ window where
  toFun q := ⟨(q.val.2, q.val.1), q.property.2, q.property.1⟩
  invFun q := ⟨(q.val.2, q.val.1), q.property.2, q.property.1⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem mem_Icc_iff_nonneg {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x ∈ Icc (0 : ℝ) 1 ↔ (true = true → 0 ≤ x) :=
  ⟨fun h _ ↦ h.1, fun h ↦ ⟨h rfl, hx.2.le⟩⟩

private theorem horizontal_vertical_axes :
    rightAngleDrawing.HasLocalAxes true horizontal vertical (0, 0) := by
  refine ⟨window, isOpen_Ioo.prod isOpen_Ioo, origin_in_window, Homeomorph.refl _, rfl, ?_, ?_⟩
  · intro q
    change q.val ∈ rightAngleDrawing.trace horizontal ↔
      q.val.2 = 0 ∧ (true = true → 0 ≤ q.val.1)
    rw [mem_horizontal_trace, mem_Icc_iff_nonneg q.property.1]
  · intro q
    change q.val ∈ rightAngleDrawing.trace vertical ↔
      q.val.1 = 0 ∧ (true = true → 0 ≤ q.val.2)
    rw [mem_vertical_trace, mem_Icc_iff_nonneg q.property.2]

private theorem vertical_horizontal_axes :
    rightAngleDrawing.HasLocalAxes true vertical horizontal (0, 0) := by
  refine ⟨window, isOpen_Ioo.prod isOpen_Ioo, origin_in_window, windowSwap, rfl, ?_, ?_⟩
  · intro q
    change q.val ∈ rightAngleDrawing.trace vertical ↔
      q.val.1 = 0 ∧ (true = true → 0 ≤ q.val.2)
    rw [mem_vertical_trace, mem_Icc_iff_nonneg q.property.2]
  · intro q
    change q.val ∈ rightAngleDrawing.trace horizontal ↔
      q.val.2 = 0 ∧ (true = true → 0 ≤ q.val.1)
    rw [mem_horizontal_trace, mem_Icc_iff_nonneg q.property.1]

private theorem common_origin : rightAngleDrawing.IsCommonEndpoint horizontal vertical (0, 0) :=
  ⟨0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, by norm_num [rightAngleDrawing, pathPoint]⟩

/-- A path with two perpendicular edges is a topological thrackle, with one endpoint meeting. -/
example : rightAngleDrawing.IsTopologicalThrackle := by
  refine ⟨inferInstance, ?_⟩
  intro e f hef
  rcases path_edge_cases e with rfl | rfl <;> rcases path_edge_cases f with rfl | rfl
  · exact (hef rfl).elim
  · exact ⟨(0, 0), trace_inter, Or.inl ⟨common_origin, horizontal_vertical_axes⟩⟩
  · obtain ⟨v, hv, hv', hp⟩ := common_origin
    exact ⟨(0, 0), by rw [inter_comm, trace_inter],
      Or.inl ⟨⟨v, hv', hv, hp⟩, vertical_horizontal_axes⟩⟩
  · exact (hef rfl).elim
