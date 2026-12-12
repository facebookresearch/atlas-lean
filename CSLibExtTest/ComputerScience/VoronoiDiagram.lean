/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The coordinate constructions adapt the tests in facebookresearch/atlas-lean,
revision 0da6d25a2b49d9ab44b38e8c47cfe9a578707737,
CSLibExtTest/Algorithms/Lean/Geometry/VoronoiDiagramTests.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. License: Apache License 2.0.
The source file does not list individual authors.
-/

module

import CSLibExt.ComputerScience.VoronoiDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar Voronoi specification tests

The coordinate constructors
`CSLibExtTest.ComputerScience.VoronoiDiagram.p`,
`CSLibExtTest.ComputerScience.VoronoiDiagram.twoSites`,
`CSLibExtTest.ComputerScience.VoronoiDiagram.triangleSites`,
`CSLibExtTest.ComputerScience.VoronoiDiagram.stripSites`, and
`CSLibExtTest.ComputerScience.VoronoiDiagram.squareSites` provide distinct planar sites.
The private characterizations
`CSLibExtTest.ComputerScience.VoronoiDiagram.two_edge`,
`CSLibExtTest.ComputerScience.VoronoiDiagram.triangle_edge`, and
`CSLibExtTest.ComputerScience.VoronoiDiagram.strip_edge` identify a line, ray and bounded segment.

## Main results

The examples use `Cslib.Algorithms.Lean.Geometry.voronoiDiagram_spec` to test cell membership,
closures, endpoint vertices and connected components; the four-way tie with an empty diagonal
edge unfolds `Cslib.Algorithms.Lean.Geometry.mem_voronoiEdge_iff` directly.
`CSLibExtTest.ComputerScience.VoronoiDiagram.finite_endpoints` derives finite endpoint sets
from all three classification branches.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 11, pp. 67–69,
  https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
  F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure",
  *ACM Computing Surveys* 23(3), 1991, p. 347.
-/

set_option autoImplicit false

open Set
open Cslib.Algorithms.Lean.Geometry
namespace CSLibExtTest.ComputerScience.VoronoiDiagram
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private noncomputable def p (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]
private noncomputable def twoSites : Fin 2 ↪ Plane where
  toFun := ![p 0 0, p 2 0]
  inj' := by
    intro i j h
    have hx := congrArg (fun q : Plane => q 0) h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | norm_num [p] at hx
private noncomputable def triangleSites : Fin 3 ↪ Plane where
  toFun := ![p 0 0, p 2 0, p 0 2]
  inj' := by
    intro i j h
    have hx := congrArg (fun q : Plane => q 0) h
    have hy := congrArg (fun q : Plane => q 1) h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | solve
        | norm_num [p] at hx
        | norm_num [p] at hy
private noncomputable def stripSites : Fin 4 ↪ Plane where
  toFun := ![p 0 0, p 2 0, p 0 2, p 0 (-2)]
  inj' := by
    intro i j h
    have hx := congrArg (fun q : Plane => q 0) h
    have hy := congrArg (fun q : Plane => q 1) h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | solve
        | norm_num [p] at hx
        | norm_num [p] at hy
private noncomputable def squareSites : Fin 4 ↪ Plane where
  toFun := ![p 0 0, p 2 0, p 0 2, p 2 2]
  inj' := by
    intro i j h
    have hx := congrArg (fun q : Plane => q 0) h
    have hy := congrArg (fun q : Plane => q 1) h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | solve
        | norm_num [p] at hx
        | norm_num [p] at hy
private theorem two_edge (q : Plane) :
    q ∈ voronoiEdge twoSites (by decide) 0 1 ↔ q 0 = 1 := by
  rw [mem_voronoiEdge_iff, and_iff_right (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Fin.forall_fin_two]
  simp only [Fin.isValue, ne_eq, not_true_eq_false, zero_ne_one, not_false_eq_true,
    lt_self_iff_false, imp_false, imp_self, one_ne_zero, IsEmpty.forall_iff, and_self, and_true]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  norm_num [twoSites, p]
  constructor <;> intro h <;> nlinarith
private theorem triangle_edge (q : Plane) :
    q ∈ voronoiEdge triangleSites (by decide) 0 1 ↔ q 0 = 1 ∧ q 1 < 1 := by
  rw [mem_voronoiEdge_iff, and_iff_right (by decide : (0 : Fin 3) ≠ 1)]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [Fin.isValue, ne_eq, not_true_eq_false, zero_ne_one, not_false_eq_true,
    lt_self_iff_false, imp_false, imp_self, Fin.succ_zero_eq_one, one_ne_zero,
    IsEmpty.forall_iff, Fin.succ_one_eq_two, Fin.reduceEq, forall_const, and_true, true_and]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sq_lt_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  norm_num [triangleSites, p]
  constructor
  · rintro ⟨h, hlt⟩
    constructor <;> nlinarith
  · rintro ⟨h, hlt⟩
    constructor <;> nlinarith
private theorem strip_edge (q : Plane) :
    q ∈ voronoiEdge stripSites (by decide) 0 1 ↔ q 0 = 1 ∧ -1 < q 1 ∧ q 1 < 1 := by
  rw [mem_voronoiEdge_iff, and_iff_right (by decide : (0 : Fin 4) ≠ 1)]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  simp only [Fin.isValue, ne_eq, not_true_eq_false, zero_ne_one, not_false_eq_true,
    lt_self_iff_false, imp_false, imp_self, Fin.succ_zero_eq_one, one_ne_zero,
    IsEmpty.forall_iff, Fin.succ_one_eq_two, Fin.reduceEq, forall_const, Fin.reduceSucc,
    and_true, true_and]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sq_lt_sq₀ dist_nonneg dist_nonneg,
    ← sq_lt_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  norm_num [stripSites, p]
  constructor
  · rintro ⟨h, hhi, hlo⟩
    constructor
    · nlinarith
    · constructor <;> nlinarith
  · rintro ⟨h, hlo, hhi⟩
    constructor
    · nlinarith
    · constructor <;> nlinarith
example : voronoiEdge twoSites (by decide) 0 1 =
    range (fun t : ℝ => p 1 0 + t • p 0 1) := by
  ext q
  rw [two_edge, mem_range]
  constructor
  · intro hq
    refine ⟨q 1, ?_⟩
    ext i
    fin_cases i <;> simp [p, hq]
  · rintro ⟨t, rfl⟩
    simp [p]
example : voronoiClosedEdge twoSites (by decide) 0 1 \
    voronoiEdge twoSites (by decide) 0 1 = ∅ := by
  rcases voronoiDiagram_spec 2 twoSites (by decide) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hclosed, _⟩
  have he : voronoiEdge twoSites (by decide) 0 1 = {q : Plane | q 0 = 1} :=
    Set.ext two_edge
  rw [(hclosed 0 1).1, he]
  have hc : IsClosed {q : Plane | q 0 = 1} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  rw [hc.closure_eq, Set.sdiff_self]
example : voronoiEdge triangleSites (by decide) 0 1 =
    (fun t : ℝ => p 1 1 + t • p 0 (-1)) '' Ioi 0 := by
  ext q
  rw [triangle_edge, mem_image]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨1 - q 1, by simpa only [mem_Ioi] using sub_pos.mpr hy, ?_⟩
    ext i
    fin_cases i <;> simp [p, hx]
  · rintro ⟨t, ht, rfl⟩
    have ht := mem_Ioi.mp ht
    simp [p]
    linarith
example : voronoiEdge stripSites (by decide) 0 1 =
    openSegment ℝ (p 1 (-1)) (p 1 1) := by
  ext q
  rw [strip_edge, openSegment_eq_image, mem_image]
  constructor
  · rintro ⟨hx, hlo, hhi⟩
    refine ⟨(q 1 + 1) / 2, ?_, ?_⟩
    · apply mem_Ioo.mpr
      constructor <;> linarith
    · ext i
      fin_cases i
      · simp [p, hx]
      · simp [p]
        ring
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp ht
    simp [p]
    constructor <;> linarith
example : connectedComponentIn {q : Plane |
    (voronoiNearestSites stripSites (by decide) q).card = 2} (p 1 0) =
      voronoiEdge stripSites (by decide) 0 1 := by
  rcases voronoiDiagram_spec 4 stripSites (by decide) with
    ⟨_, _, _, _, _, _, _, _, _, hcomponents, _, _, _⟩
  have hq : p 1 0 ∈ voronoiEdge stripSites (by decide) 0 1 := by
    rw [strip_edge]
    norm_num [p]
  obtain ⟨q, hc, he⟩ := (hcomponents (voronoiEdge stripSites (by decide) 0 1)).mp
    ⟨0, 1, rfl, p 1 0, hq⟩
  have hmem : p 1 0 ∈ connectedComponentIn {x : Plane |
      (voronoiNearestSites stripSites (by decide) x).card = 2} q := by
    rwa [← he]
  rw [he]
  exact (connectedComponentIn_eq hmem).symm
example : voronoiEdge squareSites (by decide) 0 3 = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false, mem_voronoiEdge_iff]
  rintro ⟨_, heq, hlt⟩
  have hx := hlt 1 (by decide) (by decide)
  have hy := hlt 2 (by decide) (by decide)
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg] at heq
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg] at hx hy
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at heq hx hy
  norm_num [squareSites, p] at heq hx hy
  nlinarith
example : p 1 1 ∈ voronoiVertices squareSites (by decide) := by
  rcases voronoiDiagram_spec 4 squareSites (by decide) with
    ⟨_, _, _, _, _, _, hnearest, hvertices, _, _, _, _, _⟩
  apply (hvertices (p 1 1)).mpr
  have hp : voronoiNearestSites squareSites (by decide) (p 1 1) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rw [hnearest]
    intro j
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
    fin_cases i <;> fin_cases j <;>
      norm_num [squareSites, p, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  simp [hp]

private theorem finite_endpoints (n : ℕ) (sites : Fin n ↪ Plane) (hn : 2 ≤ n)
    (i j : Fin n) (he : (voronoiEdge sites hn i j).Nonempty) :
    (voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j).Finite := by
  rcases voronoiDiagram_spec n sites hn with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hshapes⟩
  rcases hshapes i j he with ⟨a, b, _, _, _, hends⟩ |
    ⟨a, v, _, _, _, hends⟩ | ⟨a, v, _, _, _, hends⟩ <;> simp [hends]
example : p 1 1 ∈ voronoiClosedEdge triangleSites (by decide) 0 1 \
    voronoiEdge triangleSites (by decide) 0 1 ∧
      p 1 1 ∈ voronoiVertices triangleSites (by decide) := by
  rcases voronoiDiagram_spec 3 triangleSites (by decide) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hclosed, _⟩
  have he : (voronoiEdge triangleSites (by decide) 0 1).Nonempty := by
    refine ⟨p 1 0, ?_⟩
    rw [triangle_edge]
    norm_num [p]
  have hc : p 1 1 ∈ voronoiClosedEdge triangleSites (by decide) 0 1 := by
    rw [voronoiClosedEdge_eq_inter he]
    constructor <;> rw [mem_voronoiDiagram_iff] <;> intro j <;>
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg] <;> fin_cases j <;>
      norm_num [triangleSites, p, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
  have hnot : p 1 1 ∉ voronoiEdge triangleSites (by decide) 0 1 := by
    rw [triangle_edge]
    norm_num [p]
  exact ⟨⟨hc, hnot⟩, (hclosed 0 1).2 ⟨hc, hnot⟩⟩
example : (voronoiClosedEdge stripSites (by decide) 0 1 \
    voronoiEdge stripSites (by decide) 0 1).Finite := by
  apply finite_endpoints
  refine ⟨p 1 0, ?_⟩
  rw [strip_edge]
  norm_num [p]
example (y : ℝ) (hy : y = -1 ∨ y = 1) :
    p 1 y ∈ voronoiClosedEdge stripSites (by decide) 0 1 \
    voronoiEdge stripSites (by decide) 0 1 ∧
      p 1 y ∈ voronoiVertices stripSites (by decide) := by
  rcases voronoiDiagram_spec 4 stripSites (by decide) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hclosed, _⟩
  have he : (voronoiEdge stripSites (by decide) 0 1).Nonempty := by
    refine ⟨p 1 0, ?_⟩
    rw [strip_edge]
    norm_num [p]
  have hc : p 1 y ∈ voronoiClosedEdge stripSites (by decide) 0 1 := by
    rw [voronoiClosedEdge_eq_inter he]
    rcases hy with rfl | rfl <;> constructor <;> rw [mem_voronoiDiagram_iff] <;>
      intro j <;> rw [← sq_le_sq₀ dist_nonneg dist_nonneg] <;> fin_cases j <;>
      norm_num [stripSites, p, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
        Real.dist_eq, sq_abs]
  have hnot : p 1 y ∉ voronoiEdge stripSites (by decide) 0 1 := by
    rw [strip_edge]
    rcases hy with rfl | rfl <;> norm_num [p]
  exact ⟨⟨hc, hnot⟩, (hclosed 0 1).2 ⟨hc, hnot⟩⟩
example (q : Plane) : q ∈ voronoiDiagram twoSites (by decide) 0 ↔ q 0 ≤ 1 := by
  have hc := (voronoiDiagram_spec 2 twoSites (by decide)).1 0 q
  simp only [← dist_eq_norm] at hc
  rw [hc]
  simp only [Fin.forall_fin_two, le_refl, true_and]
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  norm_num [twoSites, p]
  constructor <;> intro h <;> nlinarith

end CSLibExtTest.ComputerScience.VoronoiDiagram
