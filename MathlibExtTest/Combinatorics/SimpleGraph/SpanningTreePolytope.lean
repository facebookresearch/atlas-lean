/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace MathlibExtTest.SpanningTreePolytope

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

/-- One edge between the two vertices of `Fin 2`. -/
def single : EdgeIndexedMultigraph (Fin 2) Unit where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

/-- Two parallel edges between the two vertices of `Fin 2`, with distinct identities. -/
def double : EdgeIndexedMultigraph (Fin 2) (Unit ⊕ Unit) :=
  single.disjointSum single

private theorem ends_inl : double.ends (Sum.inl ()) = s(0, 1) :=
  rfl

private theorem ends_inr : double.ends (Sum.inr ()) = s(0, 1) :=
  rfl

/-- Either single edge is a spanning tree. -/
example : double.IsSpanningTree {Sum.inl ()} := by
  refine ⟨Set.injOn_singleton _ _, ?_, ?_⟩
  · have h : fromEdgeSet (double.ends '' {Sum.inl ()}) = pathGraph 2 := by
      ext a b
      rw [Set.image_singleton, ends_inl, fromEdgeSet_adj, Set.mem_singleton_iff, pathGraph_adj]
      fin_cases a <;> fin_cases b <;> simp [Sym2.eq_iff]
    rw [h]
    exact isTree_pathGraph_add_one 1
  · simp

/-- The two parallel edges together are not a spanning tree: they share their endpoints. -/
example : ¬ double.IsSpanningTree Set.univ := by
  rintro ⟨hinj, -, -⟩
  exact Sum.inl_ne_inr
    (hinj (Set.mem_univ (Sum.inl ())) (Set.mem_univ (Sum.inr ())) (ends_inl.trans ends_inr.symm))

/-- No edge lies within a nonempty proper vertex set of `double`. -/
private theorem edgesWithin_eq_empty {S : Set (Fin 2)} (hS : S ⊂ Set.univ) :
    double.edgesWithin S = ∅ := by
  ext e
  simp only [edgesWithin, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  apply hS.ne
  ext v
  simp only [Set.mem_univ, iff_true]
  apply h
  rw [inc_iff]
  rcases e with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · rw [ends_inl]; fin_cases v <;> simp
  · rw [ends_inr]; fin_cases v <;> simp

/-- Weight `1/2` on each parallel edge lies in the spanning tree polytope. -/
example : (fun _ => (1 / 2 : ℝ)) ∈ double.spanningTreePolytope := by
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · simp [edgeSum]
    norm_num
  · intro S hS hSu
    rw [edgesWithin_eq_empty hSu]
    have h1 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).2 hS
    have h2 : (1 : ℝ) ≤ S.ncard := by exact_mod_cast h1
    simp [edgeSum]
    linarith

/-- Weight `1` on each parallel edge violates the total-weight equation `|V| - 1 = 1`. -/
example : (fun _ => (1 : ℝ)) ∉ double.spanningTreePolytope := by
  rintro ⟨-, h, -⟩
  simp [edgeSum] at h
  norm_num at h

end MathlibExtTest.SpanningTreePolytope
