/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TightNetworkClassCounting

/-! Regression checks for the unary root, pruning and duplicate-edge suppression. -/

namespace DomainsTest.Biology.Phylogenetics.ClosedNetworkClasses

open Domains.Biology.Phylogenetics.ClosedNetworkClasses

private def unary : GraphData := ⟨{0, 1}, {(0, 1)}, 0, {(1, 1)}⟩

private theorem unary_arc_lt {a b : ℕ} (h : unary.digraph.Adj a b) : a < b := by
  change (a, b) ∈ ({(0, 1)} : Finset (ℕ × ℕ)) at h
  simp only [Finset.mem_singleton, Prod.mk.injEq] at h
  omega

private theorem unaryValid : unary.IsBinary := by
  constructor
  · decide
  · intro e he
    change e ∈ ({(0, 1)} : Finset (ℕ × ℕ)) at he
    have : e = (0, 1) := Finset.mem_singleton.mp he
    subst e
    decide
  · intro v h
    have hlt {a b : ℕ} (h : Relation.TransGen unary.digraph.Adj a b) : a < b := by
      induction h with
      | single h => exact unary_arc_lt h
      | tail _ h ih => exact ih.trans (unary_arc_lt h)
    exact (lt_irrefl v) (hlt h)
  · intro v hv
    change v ∈ ({0, 1} : Finset ℕ) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by decide : (0, 1) ∈ unary.arcs)
  · decide
  · intro v hv hv₀
    change v ∈ ({0, 1} : Finset ℕ) at hv
    change v ≠ 0 at hv₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv.resolve_left hv₀ with rfl
    exact Or.inl (by decide)
  · intro e he
    change e ∈ ({(1, 1)} : Finset (ℕ × ℕ)) at he
    have : e = (1, 1) := Finset.mem_singleton.mp he
    subst e
    decide
  · intro v hv hd
    change v ∈ ({0, 1} : Finset ℕ) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact False.elim ((by decide : unary.outdegree 0 ≠ 0) hd)
    · refine ⟨1, by decide, fun i hi => ?_⟩
      change (1, i) ∈ ({(1, 1)} : Finset (ℕ × ℕ)) at hi
      exact congrArg Prod.snd (Finset.mem_singleton.mp hi)
  · intro v w i hv hw
    change (v, i) ∈ ({(1, 1)} : Finset (ℕ × ℕ)) at hv
    change (w, i) ∈ ({(1, 1)} : Finset (ℕ × ℕ)) at hw
    exact congrArg Prod.fst ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm)

private def a : Presentation := ⟨unary, unaryValid⟩

example : a.network.leafSet = {1} ∧ a.network.vertexCount = 2 := by
  change unary.leafSet = {1} ∧ unary.vertices.card = 2
  decide

example : a.network ∈ trees := by
  refine ⟨a, rfl, ?_⟩
  intro v hv
  rcases hv with ⟨hmem, hdeg⟩
  change v ∈ ({0, 1} : Finset ℕ) at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact (by decide : unary.indegree 0 ≠ 2) hdeg
  · exact (by decide : unary.indegree 1 ≠ 2) hdeg

example : OnSelectedPath unary {1} 1 := by
  refine ⟨Relation.ReflTransGen.single (by decide : (0, 1) ∈ unary.arcs), ?_⟩
  exact ⟨1, 1, by decide, by decide, Relation.ReflTransGen.refl⟩

private def triangle : GraphData := ⟨{0, 1, 2}, {(0, 1), (1, 2), (0, 2)}, 0, {(2, 1)}⟩
private def triangleSuppressed : GraphData := ⟨{0, 2}, {(0, 2)}, 0, {(2, 1)}⟩

example : Suppresses triangle triangleSuppressed := by
  refine ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rfl

end DomainsTest.Biology.Phylogenetics.ClosedNetworkClasses
