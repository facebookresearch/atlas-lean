/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildUnanimous

/-! # Unanimous arcs in parent-child consensus trees: tests -/

public section

namespace ParentChildConsensus.UnanimousTests

open Finset

private def treeA : Tree (Fin 3) :=
  ofParent 0 (fun v ↦ if v = 1 then 0 else if v = 2 then 0 else 0)
    (fun v ↦ if v = 0 then 0 else 1) (by decide)

private def treeB : Tree (Fin 3) :=
  ofParent 0 (fun v ↦ if v = 1 then 0 else if v = 2 then 1 else 0)
    (fun v ↦ if v = 0 then 0 else if v = 1 then 1 else 2) (by decide)

private def treeC : Tree (Fin 3) :=
  ofParent 1 (fun v ↦ if v = 0 then 1 else if v = 2 then 1 else 1)
    (fun v ↦ if v = 1 then 0 else 1) (by decide)

private def pairFamily : Fin 2 → Tree (Fin 3) :=
  fun i ↦ if i = 0 then treeA else treeB

private theorem pairFamily_injective : Function.Injective pairFamily := by
  decide +kernel

/-- Positive test: single-tree optimum retains the unanimous arc `(0, 1)`. -/
example : ∃ R : Tree (Fin 3),
    (∀ Q, cost pairFamily univ R ≤ cost pairFamily univ Q) ∧ (0, 1) ∈ R.1 := by
  obtain ⟨R, hopt, hret⟩ :=
    exists_unanimous_single pairFamily univ (by decide) pairFamily_injective.injOn
  exact ⟨R, hopt, hret (0, 1) (by decide +kernel)⟩

/-- Positive test: clusterwise optimum retains unanimous arcs in each cluster for `k = 1`. -/
example : ∃ (σ : Clustering (Fin 2) (Fin 1)) (R : Fin 1 → Tree (Fin 3)),
    Optimal pairFamily σ R ∧
      ∀ s, RetainsCommon pairFamily (univ.filter (σ.1 · = s)) (R s) :=
  exists_unanimous_multiple (by decide) (by decide) pairFamily pairFamily_injective

/-- Positive test: clusterwise optimum retains unanimous arcs in each cluster for `k = 2`. -/
example : ∃ (σ : Clustering (Fin 2) (Fin 2)) (R : Fin 2 → Tree (Fin 3)),
    Optimal pairFamily σ R ∧
      ∀ s, RetainsCommon pairFamily (univ.filter (σ.1 · = s)) (R s) :=
  exists_unanimous_multiple (by decide) (by decide) pairFamily pairFamily_injective

/-- Negative test: without nonemptiness of `A`, `RetainsCommon` is impossible because every
self-loop is vacuously common while no rooted tree contains a self-loop. -/
example (R : Tree (Fin 3)) : ¬ RetainsCommon pairFamily ∅ R := by
  intro hret
  have hloop : (0, 0) ∈ R.1 := hret (0, 0) (by simp)
  obtain ⟨r, hr⟩ := R.2
  exact hr.1.irrefl 0 hloop

/-- Negative test: a non-optimal candidate tree need not retain a unanimous arc. -/
example : ¬ RetainsCommon pairFamily univ treeC := by
  intro hret
  have hmem : (0, 1) ∈ treeC.1 := hret (0, 1) (by decide +kernel)
  exact (by decide +kernel : (0, 1) ∉ treeC.1) hmem

end ParentChildConsensus.UnanimousTests
