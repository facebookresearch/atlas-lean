/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.FreeSpanningForest
meta import Mathlib.Init

/-!
# Tests for the free spanning-forest cylinder law

These examples cover unordered edge codes, renaming the queried edge, the
one-vertex spanning tree, and an impossible inclusion/exclusion cylinder.
-/

set_option autoImplicit false

open MeasureTheory MetaMathlibExt.FreeSpanningForest

namespace MathlibExtTest.Probability.FreeSpanningForest

private def edge : EdgeCode := ⟨(1, 3), by decide⟩

example : EdgeCode.ofDistinct 3 1 (by decide) = edge := rfl

example : edge.relabel (Equiv.swap 1 3) = edge := by decide

example : (fun _ _ _ => false : FactorRule) |> RuleEquivariant := by
  intro _ _ _ _
  rfl

example : RuleBorel (fun _ _ _ => false) := measurable_const

private def singleton : FiniteSubgraph := ⟨{0}, ∅⟩

private theorem empty_spanningTree : (∅ : Finset EdgeCode) ∈ singleton.spanningTrees := by
  rw [FiniteSubgraph.mem_spanningTrees]
  refine ⟨by simp, rfl, ?_⟩
  intro v w
  have hv : v.val = 0 := by simpa [singleton] using v.property
  have hw : w.val = 0 := by simpa [singleton] using w.property
  have h : v = w := Subtype.ext (hv.trans hw.symm)
  subst w
  exact SimpleGraph.Reachable.refl _

private theorem singletonTrees : singleton.spanningTrees = {∅} := by
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro h
    have hsub := (FiniteSubgraph.mem_spanningTrees singleton T).mp h |>.1
    exact Finset.subset_empty.mp hsub
  · rintro rfl
    exact empty_spanningTree

example : cylinderProbability singleton ∅ {edge} = 1 := by
  simp [cylinderProbability, singletonTrees, Finset.filter_singleton]

example : cylinderProbability singleton {edge} ∅ = 0 := by
  simp [cylinderProbability, singletonTrees]

example (K : FiniteSubgraph) : cylinderProbability K {edge} {edge} = 0 :=
  cylinderProbability_eq_zero_of_mem_both K _ _ (Finset.mem_singleton_self edge)
    (Finset.mem_singleton_self edge)

example : Cylinder {edge} {edge} = ∅ := by
  ext x
  simp [Cylinder]

end MathlibExtTest.Probability.FreeSpanningForest
