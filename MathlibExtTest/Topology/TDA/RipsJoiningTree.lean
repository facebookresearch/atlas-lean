/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.RipsJoiningTree
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas

open MathlibExt.Topology.TDA SimpleGraph

-- In the maximum metric the six distances are 5, 6, 8, 10, 11, and 12. The side from 2 to 3
-- is the unique relative neighborhood edge that does not join components at its birth scale.
private def cloud : Fin 4 → ℤ × ℤ := ![(0, 5), (4, -1), (0, -6), (-8, 4)]
private def weight (a b : Fin 4) : ℤ :=
  max |(cloud a).1 - (cloud b).1| |(cloud a).2 - (cloud b).2|

private lemma dist_cloud (a b : Fin 4) : dist (cloud a) (cloud b) = (weight a b : ℝ) := by
  simp [weight, Prod.dist_eq, Int.dist_eq, Int.cast_max]

private lemma distinct_cloud : Set.InjOn (fun e : Fin 4 × Fin 4 ↦ dist (cloud e.1) (cloud e.2))
    {e | e.1 < e.2} := by
  have h : ∀ a b : Fin 4 × Fin 4, a.1 < a.2 → b.1 < b.2 →
      weight a.1 a.2 = weight b.1 b.2 → a = b := by decide
  intro a ha b hb hab
  change dist (cloud a.1) (cloud a.2) = dist (cloud b.1) (cloud b.2) at hab
  rw [dist_cloud, dist_cloud] at hab
  exact h a b ha hb (Int.cast_inj.mp hab)

example : ((relativeNeighborhoodGraph cloud) \ (ripsJoiningGraph cloud)).edgeSet.ncard = 1 := by
  let R := relativeNeighborhoodGraph cloud
  let T := ripsJoiningGraph cloud
  have hr : R.Adj 2 3 := by
    refine ⟨by decide, ?_⟩
    simp only [dist_cloud, Int.cast_lt]
    decide
  have hpath : ¬ T.Adj 2 3 := by
    intro h
    let G := strictRipsGraph cloud (dist (cloud 2) (cloud 3))
    have short {i j : Fin 4} (hne : i ≠ j) (hij : weight i j < weight 2 3) : G.Adj i j := by
      refine ⟨hne, ?_⟩
      simpa only [dist_cloud, Int.cast_lt] using hij
    exact h (((short (i := 2) (j := 1) (by decide) (by decide)).reachable.trans
      (short (i := 1) (j := 0) (by decide) (by decide)).reachable).trans
      (short (i := 0) (j := 3) (by decide) (by decide)).reachable)
  have hmem : s((2 : Fin 4), 3) ∈ (R \ T).edgeSet := (sdiff_adj ..).mpr ⟨hr, hpath⟩
  have hpos := (Set.ncard_pos (s := (R \ T).edgeSet)).mpr ⟨_, hmem⟩
  obtain ⟨hc, hu⟩ := ripsRemainingEdges_count cloud (by decide) distinct_cloud
  change (R \ T).edgeSet.ncard + (4 - 1) = R.edgeSet.ncard at hc
  change R.edgeSet.ncard ≤ 4 at hu
  change (R \ T).edgeSet.ncard = 1
  omega

-- With tied distances, all three sides can pass the strict component test simultaneously.
example {X : Type*} [MetricSpace X] (p : Fin 3 → X)
    (h : ∀ {i j : Fin 3}, i ≠ j → dist (p i) (p j) = 1) :
    ripsJoiningGraph p = ⊤ := by
  ext a b
  rw [top_adj]
  constructor
  · exact Adj.ne
  · intro hab hp
    obtain ⟨walk⟩ := hp
    cases walk with
    | nil => exact hab rfl
    | cons step _ =>
      have hl := step.2
      rw [h step.1, h hab] at hl
      exact lt_irrefl _ hl
