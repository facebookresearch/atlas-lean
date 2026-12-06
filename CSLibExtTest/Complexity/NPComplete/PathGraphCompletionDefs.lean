/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathGraphCompletionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs (IsUndirectedPathGraph)
open SimpleGraph

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathGraphCompletionInstance) :
    pathGraphCompletionDec (bitEncode i) = true ↔ WellFormed i ∧ PathGraphCompletionFeasible i := by
  simp [pathGraphCompletionDec, bitDecode_bitEncode]

/-- Two vertices of the vertex set of a path are joined by a path inside that set. -/
private theorem convex_of_path {m : ℕ} {T : SimpleGraph (Fin m)} {a b : Fin m} (p : T.Walk a b)
    {x y : Fin m} (hx : x ∈ p.support) (hy : y ∈ p.support) :
    ∃ q : T.Walk x y, q.IsPath ∧ ∀ t ∈ q.support, t ∈ p.support := by
  classical
  refine ⟨((p.takeUntil x hx).reverse.append (p.takeUntil y hy)).bypass,
    Walk.bypass_isPath _, fun t ht => ?_⟩
  have ht' := Walk.support_bypass_subset_support _ ht
  rw [Walk.support_append, Walk.support_reverse] at ht'
  rcases List.mem_append.mp ht' with h | h
  · exact Walk.support_takeUntil_subset_support _ _ (List.mem_reverse.mp h)
  · exact Walk.support_takeUntil_subset_support _ _ (List.mem_of_mem_tail h)

/-- A set of tree vertices in which any two are joined by a path inside the set. -/
private def Convex {m : ℕ} (T : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ q : T.Walk x y, q.IsPath ∧ ∀ t ∈ q.support, t ∈ S

/-- In an acyclic graph, joining `x` to `z` through a set `S₁ ∪ S₂` or through `S₃ ∪ S₄` gives
the same path, which therefore stays in both unions. -/
private theorem unique_path_mem {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsAcyclic)
    {S₁ S₂ S₃ S₄ : Finset (Fin m)} (h₁ : Convex T S₁) (h₂ : Convex T S₂) (h₃ : Convex T S₃)
    (h₄ : Convex T S₄) {x y z w : Fin m} (hx₁ : x ∈ S₁) (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂)
    (hz₂ : z ∈ S₂) (hx₃ : x ∈ S₃) (hw₃ : w ∈ S₃) (hw₄ : w ∈ S₄) (hz₄ : z ∈ S₄) :
    ∃ q : T.Walk x z, ∀ t ∈ q.support, (t ∈ S₁ ∨ t ∈ S₂) ∧ (t ∈ S₃ ∨ t ∈ S₄) := by
  classical
  obtain ⟨p₁, -, hp₁⟩ := h₁ x hx₁ y hy₁
  obtain ⟨p₂, -, hp₂⟩ := h₂ y hy₂ z hz₂
  obtain ⟨p₃, -, hp₃⟩ := h₃ x hx₃ w hw₃
  obtain ⟨p₄, -, hp₄⟩ := h₄ w hw₄ z hz₄
  have e := (hT.subsingleton_path x z).elim ⟨(p₁.append p₂).bypass, Walk.bypass_isPath _⟩
    ⟨(p₃.append p₄).bypass, Walk.bypass_isPath _⟩
  refine ⟨(p₁.append p₂).bypass, fun t ht => ⟨?_, ?_⟩⟩
  · have := Walk.support_bypass_subset_support _ ht
    rw [Walk.support_append] at this
    rcases List.mem_append.mp this with h | h
    · exact Or.inl (hp₁ t h)
    · exact Or.inr (hp₂ t (List.mem_of_mem_tail h))
  · have ht' : t ∈ (p₃.append p₄).bypass.support := by
      have := congrArg (fun q : T.Path x z => (q : T.Walk x z).support) e
      simp only at this
      rwa [← this]
    have := Walk.support_bypass_subset_support _ ht'
    rw [Walk.support_append] at this
    rcases List.mem_append.mp this with h | h
    · exact Or.inl (hp₃ t h)
    · exact Or.inr (hp₄ t (List.mem_of_mem_tail h))

/-- A walk from a vertex of `S` to a vertex outside `S` whose vertices all lie in `S ∪ S'` has an
edge from `S` to `S'`. -/
private theorem cross_edge {m : ℕ} {T : SimpleGraph (Fin m)} {S S' : Finset (Fin m)} {x z : Fin m}
    (q : T.Walk x z) (hq : ∀ t ∈ q.support, t ∈ S ∨ t ∈ S') (hx : x ∈ S) (hz : z ∉ S) :
    ∃ u v, u ∈ S ∧ v ∈ S' ∧ T.Adj u v := by
  obtain ⟨d, hd, h1, h2⟩ := q.exists_boundary_dart (S : Set (Fin m)) hx hz
  have := hq _ (Walk.dart_snd_mem_support_of_mem_darts q hd)
  exact ⟨d.fst, d.snd, h1, this.resolve_left h2, d.adj⟩

/-- Four paths of a tree cannot intersect in a 4-cycle pattern: `A` meets `B`, `B` meets `C`,
`C` meets `D` and `D` meets `A`, while `A, C` and `B, D` are disjoint. The two diagonals of the
pattern give tree edges from `A ∩ B` to `C ∩ D` and from `B ∩ C` to `D ∩ A`, and these close a
cycle through `B` and `D`. -/
private theorem no_c4 {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsAcyclic)
    {A B C D : Finset (Fin m)} (hA : Convex T A) (hB : Convex T B) (hC : Convex T C)
    (hD : Convex T D) (hAB : (A ∩ B).Nonempty) (hBC : (B ∩ C).Nonempty) (hCD : (C ∩ D).Nonempty)
    (hDA : (D ∩ A).Nonempty) (hAC : ∀ t, t ∈ A → t ∉ C) (hBD : ∀ t, t ∈ B → t ∉ D) : False := by
  classical
  obtain ⟨x, hx⟩ := hAB
  obtain ⟨y, hy⟩ := hBC
  obtain ⟨z, hz⟩ := hCD
  obtain ⟨w, hw⟩ := hDA
  simp only [Finset.mem_inter] at hx hy hz hw
  -- the path from `x` to `z` stays in `A ∩ B` or `C ∩ D`
  obtain ⟨q, hq⟩ := unique_path_mem hT hB hC hA hD hx.2 hy.1 hy.2 hz.1 hx.1 hw.2 hw.1 hz.2
  obtain ⟨u, v, hu, hv, huv⟩ := cross_edge (S := A ∩ B) (S' := C ∩ D) q
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hq t ht
      simp only [Finset.mem_inter]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl ⟨h2, h1⟩
      · exact absurd h2 (hBD t h1)
      · exact absurd h1 (hAC t h2)
      · exact Or.inr ⟨h1, h2⟩)
    (by simp [hx.1, hx.2]) (fun h => hAC z (Finset.mem_inter.mp h).1 hz.1)
  -- the path from `y` to `w` stays in `B ∩ C` or `D ∩ A`
  obtain ⟨r, hr⟩ := unique_path_mem hT hB hA hC hD hy.1 hx.2 hx.1 hw.2 hy.2 hz.1 hz.2 hw.1
  obtain ⟨u', v', hu', hv', huv'⟩ := cross_edge (S := B ∩ C) (S' := D ∩ A) r
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hr t ht
      simp only [Finset.mem_inter]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd h2 (hBD t h1)
      · exact absurd h2 (hAC t h1)
      · exact Or.inr ⟨h2, h1⟩)
    (by simp [hy.1, hy.2]) (fun h => hBD w (Finset.mem_inter.mp h).1 hw.1)
  simp only [Finset.mem_inter] at hu hv hu' hv'
  obtain ⟨α, hα, hαB⟩ := hB u' hu'.1 u hu.2
  obtain ⟨β, hβ, hβD⟩ := hD v hv.2 v' hv'.1
  have hp : (β.append (Walk.cons huv'.symm α)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨(Walk.isPath_def _).mp hβ, (Walk.isPath_def _).mp hα, ?_⟩
    intro a ha b hb e
    subst e
    exact hBD a (hαB a hb) (hβD a ha)
  refine hT _ ((Walk.cons_isCycle_iff _ huv).mpr ⟨hp, fun he => ?_⟩)
  rw [Walk.edges_append, Walk.edges_cons] at he
  rcases List.mem_append.mp he with he | he
  · exact hBD u hu.2 (hβD u (Walk.fst_mem_support_of_mem_edges _ he))
  · rcases List.mem_cons.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hBD u hu.2 (h1 ▸ hv'.1)
      · exact hAC u hu.1 (h1 ▸ hu'.2)
    · exact hBD v (hαB v (Walk.snd_mem_support_of_mem_edges _ he)) hv.2

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PathGraphCompletionInstance := (3, [(0, 1), (1, 2)], K)

/-- The path is the intersection graph of the paths `{0}`, `{0, 1}` and `{1}` of the tree with
two vertices. -/
private theorem p3_pathGraph (K : ℕ) : IsUndirectedPathGraph (Graph (p3 K)) := by
  have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := SimpleGraph.pathGraph_adj.2 (by decide)
  refine ⟨2, SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph_add_one 1,
    ![{0}, {0, 1}, {1}], fun v => ?_, ?_⟩
  · fin_cases v
    · exact ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    · refine ⟨0, 1, .cons h01 .nil, by rw [SimpleGraph.Walk.isPath_def]; simp,
        by ext x; fin_cases x <;> simp⟩
    · exact ⟨1, 1, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide

/-- The path is already an undirected path graph, so no edge is needed: the decision problem
accepts it with the bound `0`, which well-formedness allows. -/
example : pathGraphCompletionDec (bitEncode (p3 0)) = true := by
  have hw : WellFormed (p3 0) := by unfold WellFormed; decide
  have hf : PathGraphCompletionFeasible (p3 0) :=
    ⟨Graph (p3 0), le_rfl, by simp, p3_pathGraph 0⟩
  simp [pathGraphCompletionDec, bitDecode_bitEncode, hw, hf]

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with bound `K`. -/
private abbrev c4 (K : ℕ) : PathGraphCompletionInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], K)

/-- The 4-cycle is not an undirected path graph, so with no added edge it cannot be completed. -/
private theorem c4_not_feasible : ¬ PathGraphCompletionFeasible (c4 0) := by
  rintro ⟨H, hle, hcard, m, T, hT, P, hP, hadj⟩
  have hempty : H.edgeSet \ (Graph (c4 0)).edgeSet = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hcard)
  have hH : ∀ a b, H.Adj a b → (Graph (c4 0)).Adj a b := fun a b h => by
    by_contra hn
    have : s(a, b) ∈ H.edgeSet \ (Graph (c4 0)).edgeSet := ⟨h, hn⟩
    rw [hempty] at this
    exact this
  have key : ∀ a b : Fin 4, a ≠ b → ((P a ∩ P b).Nonempty ↔ (Graph (c4 0)).Adj a b) :=
    fun a b hab => (hadj a b hab).symm.trans ⟨hH a b, fun h => hle h⟩
  have conv : ∀ v, Convex T (P v) := by
    intro v x hx y hy
    obtain ⟨a, b, p, -, hp⟩ := hP v
    rw [← hp, List.mem_toFinset] at hx hy
    obtain ⟨q, hq, hqs⟩ := convex_of_path p hx hy
    exact ⟨q, hq, fun t ht => by rw [← hp, List.mem_toFinset]; exact hqs t ht⟩
  have adjc : ∀ a b : Fin 4, (Graph (c4 0)).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
        ((b : ℕ), (a : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) :=
    fun _ _ => SimpleGraph.fromRel_adj _ _ _
  refine no_c4 hT.isAcyclic (conv 0) (conv 1) (conv 2) (conv 3)
    ((key 0 1 (by decide)).mpr (by rw [adjc]; decide))
    ((key 1 2 (by decide)).mpr (by rw [adjc]; decide))
    ((key 2 3 (by decide)).mpr (by rw [adjc]; decide))
    ((key 3 0 (by decide)).mpr (by rw [adjc]; decide))
    (fun t h0 h2 => ?_) (fun t h1 h3 => ?_)
  · have := (key 0 2 (by decide)).mp ⟨t, Finset.mem_inter.mpr ⟨h0, h2⟩⟩
    rw [adjc] at this
    revert this
    decide
  · have := (key 1 3 (by decide)).mp ⟨t, Finset.mem_inter.mpr ⟨h1, h3⟩⟩
    rw [adjc] at this
    revert this
    decide

/-- The 4-cycle is well formed, but it is not an undirected path graph: the decision problem
rejects the bound `0`. -/
example : WellFormed (c4 0) ∧ pathGraphCompletionDec (bitEncode (c4 0)) = false :=
  ⟨by unfold WellFormed; decide, by simp [pathGraphCompletionDec, bitDecode_bitEncode,
      c4_not_feasible]⟩

/-- The single edge `0 - 1` is the intersection graph of two one-vertex paths of the one-vertex
tree. -/
private theorem edge_pathGraph :
    IsUndirectedPathGraph (Graph ((2, [(0, 1), (1, 0)], 0) : PathGraphCompletionInstance)) := by
  refine ⟨1, SimpleGraph.pathGraph 1, SimpleGraph.isTree_pathGraph.2 (by decide),
    fun _ => {0}, fun _ => ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩, fun u v huv => ?_⟩
  simp only [Finset.inter_self, Finset.singleton_nonempty, iff_true, Graph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp_all

/-- An edge listed in both directions describes a path graph, so it is feasible with the bound
`0`, but the instance is malformed. -/
example : PathGraphCompletionFeasible ((2, [(0, 1), (1, 0)], 0) : PathGraphCompletionInstance) ∧
    pathGraphCompletionDec (bitEncode ((2, [(0, 1), (1, 0)], 0) :
      PathGraphCompletionInstance)) = false := by
  have h : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0) : PathGraphCompletionInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨_, le_rfl, by simp, edge_pathGraph⟩,
    by simp [pathGraphCompletionDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathGraphCompletionDec [true] = false := by
  have h : bitDecode (α := PathGraphCompletionInstance) [true] = none := rfl
  simp [pathGraphCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathGraphCompletion
