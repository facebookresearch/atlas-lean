/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.MatchingPolytope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The triangle `⊤ : SimpleGraph (Fin 3)` shows that the degree constraints of
`matchingPolytope_eq` are not enough without its odd-set constraints. With the edge incidence of
that theorem:

* one half on every edge satisfies every degree constraint and has total `3 / 2`, and summing the
  three degree constraints bounds every degree-feasible total by `3 / 2`, so the degree-only
  optimum is exactly `3 / 2` (`isGreatest_degreePolytope`);
* the odd-set inequality for the three vertices bounds every point of the matching polytope by
  `1` (`sum_le_one_of_mem_matchingPolytope`), so every matching has at most one edge, and the
  single edge `s(0, 1)` is a matching with one edge: the integral optimum is exactly `1`
  (`isGreatest_matching`);
* hence all-halves lies outside the matching polytope (`half_not_mem_matchingPolytope`) and the
  degree-only optimum strictly exceeds every point of it (`degreePolytope_gap`).

This is one instance; it does not say that a matching polytope is non-integral once the odd-set
constraints are present, which `matchingPolytope_eq` rules out. -/

@[expose] public section

open Finset MathlibExt.Combinatorics.MatchingPolytopeWanted

namespace MathlibExtTest.Combinatorics.MatchingPolytopeTriangle

/-- The triangle. -/
abbrev triangle : SimpleGraph (Fin 3) := ⊤

/-- The degree-only fractional matching polytope of the triangle: the nonnegativity and vertex
degree constraints of `matchingPolytope_eq`, without the odd-set constraints. -/
def degreePolytope : Set (triangle.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ v : Fin 3,
    ∑ e ∈ univ.filter (fun e : triangle.edgeSet => v ∈ (e : Sym2 (Fin 3))), x e ≤ 1}

/-- One half on every edge. -/
noncomputable def half : triangle.edgeSet → ℝ :=
  fun _ => 1 / 2

theorem card_edgeSet : Fintype.card triangle.edgeSet = 3 := by
  decide

theorem card_incident (v : Fin 3) :
    (univ.filter (fun e : triangle.edgeSet => v ∈ (e : Sym2 (Fin 3)))).card = 2 := by
  revert v; decide

theorem sum_half : ∑ e, half e = 3 / 2 := by
  simp only [half, sum_const, card_univ, card_edgeSet, nsmul_eq_mul]; norm_num

/-- **Feasibility certificate.** All-halves meets every degree constraint (with equality). -/
theorem half_mem_degreePolytope : half ∈ degreePolytope := by
  refine ⟨fun _ => by norm_num [half], fun v => ?_⟩
  simp only [half, sum_const, card_incident, nsmul_eq_mul]
  norm_num

/-- **Summing certificate.** Each edge has two ends, so adding the three degree constraints gives
`2 * ∑ e, x e ≤ 3`. -/
theorem sum_le_of_mem_degreePolytope {x : triangle.edgeSet → ℝ} (hx : x ∈ degreePolytope) :
    ∑ e, x e ≤ 3 / 2 := by
  have hcount : ∑ v : Fin 3,
      ∑ e ∈ univ.filter (fun e : triangle.edgeSet => v ∈ (e : Sym2 (Fin 3))), x e =
      2 * ∑ e, x e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have h2 : (univ.filter (fun v : Fin 3 => v ∈ (e : Sym2 (Fin 3)))).card = 2 := by
      revert e; decide
    rw [h2]; norm_num
  have := Finset.sum_le_sum (s := univ) fun v _ => hx.2 v
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  norm_num at this
  linarith

/-- **The degree-only optimum of the triangle is exactly `3 / 2`.** -/
theorem isGreatest_degreePolytope :
    IsGreatest ((fun x : triangle.edgeSet → ℝ => ∑ e, x e) '' degreePolytope) (3 / 2) :=
  ⟨⟨half, half_mem_degreePolytope, sum_half⟩, by
    rintro _ ⟨x, hx, rfl⟩; exact sum_le_of_mem_degreePolytope hx⟩

private theorem filter_mem_sym2_univ :
    univ.filter (fun e : triangle.edgeSet => (e : Sym2 (Fin 3)) ∈ (univ : Finset (Fin 3)).sym2) =
      univ := by
  ext e; simp

/-- **Odd-set certificate.** By `matchingPolytope_eq` for the odd set of all three vertices,
every point of the triangle's matching polytope has total at most `1`. -/
theorem sum_le_one_of_mem_matchingPolytope {x : triangle.edgeSet → ℝ}
    (hx : x ∈ matchingPolytope triangle) : ∑ e, x e ≤ 1 := by
  rw [matchingPolytope_eq] at hx
  have h := hx.2.2 univ (by decide)
  rw [filter_mem_sym2_univ] at h
  simpa using h

/-- Every matching of the triangle has at most one edge. -/
theorem sum_edgeIncidence_le_one {M : triangle.Subgraph} (hM : M.IsMatching) :
    ∑ e, edgeIncidence triangle M e ≤ 1 :=
  sum_le_one_of_mem_matchingPolytope (subset_convexHull ℝ _ ⟨M, hM, rfl⟩)

/-- The matching consisting of the single edge `s(0, 1)`. -/
abbrev edge01 : triangle.Subgraph :=
  triangle.subgraphOfAdj (by simp : triangle.Adj 0 1)

theorem edge01_isMatching : edge01.IsMatching :=
  SimpleGraph.Subgraph.IsMatching.subgraphOfAdj _

theorem sum_edgeIncidence_edge01 : ∑ e, edgeIncidence triangle edge01 e = 1 := by
  classical
  let e01 : triangle.edgeSet := ⟨s(0, 1), triangle.mem_edgeSet.mpr (by simp)⟩
  have h (e : triangle.edgeSet) :
      edgeIncidence triangle edge01 e = if e01 = e then 1 else 0 := by
    unfold edgeIncidence
    rw [SimpleGraph.edgeSet_subgraphOfAdj]
    by_cases he : (e : Sym2 (Fin 3)) = s(0, 1)
    · have h' : e01 = e := Subtype.ext he.symm
      simp only [he, h', Set.mem_singleton_iff, ite_true]
    · have h' : e01 ≠ e := fun h => he (congrArg Subtype.val h).symm
      simp only [he, h', Set.mem_singleton_iff, ite_false]
  simp only [h, Finset.sum_ite_eq, mem_univ, ite_true]

/-- **The integral optimum of the triangle is exactly `1`**, attained by a single edge. -/
theorem isGreatest_matching :
    IsGreatest ((fun x : triangle.edgeSet → ℝ => ∑ e, x e) ''
      {x | ∃ M : triangle.Subgraph, M.IsMatching ∧ x = edgeIncidence triangle M}) 1 := by
  refine ⟨⟨edgeIncidence triangle edge01, ⟨edge01, edge01_isMatching, rfl⟩,
    sum_edgeIncidence_edge01⟩, ?_⟩
  rintro _ ⟨x, ⟨M, hM, rfl⟩, rfl⟩
  exact sum_edgeIncidence_le_one hM

/-- **All-halves is degree-feasible but outside the matching polytope.** -/
theorem half_not_mem_matchingPolytope : half ∉ matchingPolytope triangle := by
  intro h
  have := sum_le_one_of_mem_matchingPolytope h
  rw [sum_half] at this
  norm_num at this

/-- The degree-only polytope has a point whose total strictly exceeds that of every point of the
matching polytope. -/
theorem degreePolytope_gap :
    ∃ x ∈ degreePolytope, ∀ y ∈ matchingPolytope triangle, ∑ e, y e < ∑ e, x e :=
  ⟨half, half_mem_degreePolytope, fun y hy => by
    have := sum_le_one_of_mem_matchingPolytope hy
    rw [sum_half]; linarith⟩

/-- Negative control: degree constraints alone do not bound the total by the integral optimum. -/
example : ¬ ∀ x ∈ degreePolytope, ∑ e, x e ≤ 1 := by
  intro h
  have := h half half_mem_degreePolytope
  rw [sum_half] at this
  norm_num at this

end MathlibExtTest.Combinatorics.MatchingPolytopeTriangle

#print axioms MathlibExtTest.Combinatorics.MatchingPolytopeTriangle.isGreatest_degreePolytope
#print axioms MathlibExtTest.Combinatorics.MatchingPolytopeTriangle.isGreatest_matching
open MathlibExtTest.Combinatorics.MatchingPolytopeTriangle in
#print axioms sum_le_one_of_mem_matchingPolytope
#print axioms MathlibExtTest.Combinatorics.MatchingPolytopeTriangle.half_not_mem_matchingPolytope
#print axioms MathlibExtTest.Combinatorics.MatchingPolytopeTriangle.degreePolytope_gap
