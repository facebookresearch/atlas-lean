/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TightNetworkClassCounting

/-! Regression checks for the unary root, labelled counting, and restriction steps. -/

namespace DomainsTest.Biology.Phylogenetics.ClosedNetworkClasses

open Domains.Biology.Phylogenetics.ClosedNetworkClasses

private def unary (r l : ℕ) : GraphData := ⟨{r, r + 1}, {(r, r + 1)}, r, {(r + 1, l)}⟩

private theorem unaryVertex_cases {r l v : ℕ} (h : v ∈ (unary r l).vertices) :
    v = r ∨ v = r + 1 := by
  simpa [unary] using h

private theorem unary_arc_lt {r l a b : ℕ} (h : (unary r l).digraph.Adj a b) : a < b := by
  change (a, b) ∈ ({(r, r + 1)} : Finset (ℕ × ℕ)) at h
  simp only [Finset.mem_singleton, Prod.mk.injEq] at h
  omega

private theorem unaryValid (r l : ℕ) (hl : 0 < l) : (unary r l).IsBinary := by
  constructor
  · simp [unary]
  · intro e he
    change e ∈ ({(r, r + 1)} : Finset (ℕ × ℕ)) at he
    have : e = (r, r + 1) := Finset.mem_singleton.mp he
    subst e
    simp [unary]
  · intro v h
    have hlt {a b : ℕ} (h : Relation.TransGen (unary r l).digraph.Adj a b) : a < b := by
      induction h with
      | single h => exact unary_arc_lt h
      | tail _ h ih => exact ih.trans (unary_arc_lt h)
    exact (lt_irrefl v) (hlt h)
  · intro v hv
    rcases unaryVertex_cases hv with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (show (r, r + 1) ∈ (unary r l).arcs by simp [unary])
  · change (({(r, r + 1)} : Finset (ℕ × ℕ)).filter (fun e => e.2 = r)).card = 0 ∧
      (({(r, r + 1)} : Finset (ℕ × ℕ)).filter (fun e => e.1 = r)).card = 1
    simp [Finset.filter_singleton]
  · intro v hv hv₀
    change v ≠ r at hv₀
    rcases (unaryVertex_cases hv).resolve_left hv₀ with rfl
    exact Or.inl (by simp [unary, GraphData.indegree, GraphData.outdegree, Finset.filter_singleton])
  · intro e he
    change e ∈ ({(r + 1, l)} : Finset (ℕ × ℕ)) at he
    have : e = (r + 1, l) := Finset.mem_singleton.mp he
    subst e
    exact ⟨by simp [unary], by simp [unary, GraphData.outdegree, Finset.filter_singleton], hl⟩
  · intro v hv hd
    rcases unaryVertex_cases hv with rfl | rfl
    · simp [unary, GraphData.outdegree, Finset.filter_singleton] at hd
    · refine ⟨l, by simp [unary], fun i hi => ?_⟩
      change (r + 1, i) ∈ ({(r + 1, l)} : Finset (ℕ × ℕ)) at hi
      exact congrArg Prod.snd (Finset.mem_singleton.mp hi)
  · intro v w i hv hw
    change (v, i) ∈ ({(r + 1, l)} : Finset (ℕ × ℕ)) at hv
    change (w, i) ∈ ({(r + 1, l)} : Finset (ℕ × ℕ)) at hw
    exact congrArg Prod.fst ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm)

private def present (r l : ℕ) (hl : 0 < l) : Presentation := ⟨unary r l, unaryValid r l hl⟩

private def a : Presentation := present 0 1 (by decide)
private def renamed : Presentation := present 7 1 (by decide)
private def relabelled : Presentation := present 7 2 (by decide)

private def unaryVertexMap (r l s m : ℕ) (v : {v // v ∈ (unary r l).vertices}) :
    {v // v ∈ (unary s m).vertices} :=
  if v.val = r then ⟨s, by simp [unary]⟩ else ⟨s + 1, by simp [unary]⟩

private theorem unaryVertexMap_root (r l s m : ℕ) :
    (unaryVertexMap r l s m ⟨r, by simp [unary]⟩).val = s := by
  simp [unaryVertexMap]

private theorem unaryVertexMap_inverse (r l s m : ℕ) (v : {v // v ∈ (unary r l).vertices}) :
    unaryVertexMap s m r l (unaryVertexMap r l s m v) = v := by
  rcases v with ⟨v, hv⟩
  rcases unaryVertex_cases hv with rfl | rfl <;>
    apply Subtype.ext <;> simp [unaryVertexMap]

private def unaryShapeIso (r l s m : ℕ) (hl : 0 < l) (hm : 0 < m) :
    ShapeIso (present r l hl) (present s m hm) where
  verts := ⟨unaryVertexMap r l s m, unaryVertexMap s m r l,
    unaryVertexMap_inverse r l s m, unaryVertexMap_inverse s m r l⟩
  root_eq := unaryVertexMap_root r l s m
  arc_iff := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    change ((unaryVertexMap r l s m ⟨u, hu⟩).val,
      (unaryVertexMap r l s m ⟨v, hv⟩).val) ∈ (unary s m).arcs ↔ (u, v) ∈ (unary r l).arcs
    rcases unaryVertex_cases hu with rfl | rfl <;>
      rcases unaryVertex_cases hv with rfl | rfl <;>
      simp [unary, unaryVertexMap]

example : a.network = renamed.network := by
  apply Quotient.sound
  change LabelIso a renamed
  refine ⟨unaryShapeIso 0 1 7 1 (by decide) (by decide), ?_⟩
  rintro ⟨v, hv⟩ i
  change ((unaryVertexMap 0 1 7 1 ⟨v, hv⟩).val, i) ∈ (unary 7 1).labels ↔
    (v, i) ∈ (unary 0 1).labels
  rcases unaryVertex_cases hv with rfl | rfl <;> simp [unary, unaryVertexMap]

example : IsRelabeling a.network relabelled.network ∧ a.network ≠ relabelled.network := by
  refine ⟨⟨a, relabelled, rfl, rfl, ⟨unaryShapeIso 0 1 7 2 (by decide) (by decide)⟩⟩, ?_⟩
  intro h
  have hlabels := congrArg Network.leafSet h
  change (unary 0 1).leafSet = (unary 7 2).leafSet at hlabels
  exact (by decide : (unary 0 1).leafSet ≠ (unary 7 2).leafSet) hlabels

example : a.network.leafSet = {1} ∧ a.network.vertexCount = 2 := by
  change (unary 0 1).leafSet = {1} ∧ (unary 0 1).vertices.card = 2
  decide

private theorem a_mem_trees : a.network ∈ trees := by
  refine ⟨a, rfl, ?_⟩
  rintro v ⟨hv, hdeg⟩
  rcases unaryVertex_cases hv with rfl | rfl
  · exact (by decide : (unary 0 1).indegree 0 ≠ 2) hdeg
  · exact (by decide : (unary 0 1).indegree 1 ≠ 2) hdeg

example : a.network ∈ below trees 2 := by
  exact ⟨a_mem_trees, by change (unary 0 1).leafSet ⊆ Finset.Icc 1 2; decide⟩

example : a.network.leafSet ≠ Finset.Icc 1 2 := by
  change (unary 0 1).leafSet ≠ Finset.Icc 1 2
  decide

example : a.network.leafSet = Finset.Icc 1 1 := by
  change (unary 0 1).leafSet = Finset.Icc 1 1
  decide

example : OnSelectedPath (unary 0 1) {1} 1 := by
  refine ⟨Relation.ReflTransGen.single (by decide : (0, 1) ∈ (unary 0 1).arcs), ?_⟩
  exact ⟨1, 1, by decide, by decide, Relation.ReflTransGen.refl⟩

private def triangle : GraphData := ⟨{0, 1, 2}, {(0, 1), (1, 2), (0, 2)}, 0, {(2, 1)}⟩
private def triangleSuppressed : GraphData := ⟨{0, 2}, {(0, 2)}, 0, {(2, 1)}⟩

example : Suppresses triangle triangleSuppressed := by
  refine ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rfl

end DomainsTest.Biology.Phylogenetics.ClosedNetworkClasses
