/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.BalancedMSTDendriticBranching
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of balanced dendritic growth -/

@[expose] public section

open DendriticBranching

-- With 5 units of new wire after a 12-unit route, the path charged is 17, not 12.
-- In the Euclidean 5-12-13 triangle the indirect route wins at factor one, ties at two,
-- and loses at three. A star at factor one is not a model invariant.
example : attachmentCost 1 5 12 < attachmentCost 1 13 0 ∧
    attachmentCost 2 5 12 = attachmentCost 2 13 0 ∧
    attachmentCost 3 13 0 < attachmentCost 3 5 12 := by norm_num [attachmentCost]

-- A collinear detour that overshoots and comes back is not a straight path.
example : ¬ Straight (id : ℝ → ℝ) 0 [3] 2 := by
  rw [← pathLength_eq_iff_straight]
  norm_num [pathLength, Real.dist_eq]

-- A carrier between the soma and the target gives equality without a direct edge.
example : Straight (id : ℝ → ℝ) 0 [1] 2 := by
  rw [← pathLength_eq_iff_straight]
  norm_num [pathLength, Real.dist_eq]

-- With no carriers the initial state already spans the cloud, even at zero factor.
example (x : Fin 1 → EuclideanSpace ℝ (Fin 3)) :
    Growth x 0 0 Finset.univ ⊥ (fun _ => []) := by
  rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide]
  exact .start le_rfl

-- Run the actual transition on a two-point cloud: there is exactly one frontier pair.
example (b : ℝ) (hb : 0 ≤ b) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    ∃ routes, Growth x 0 b Finset.univ (SimpleGraph.edge 0 1) routes ∧ routes 1 = [0] := by
  have h := Growth.attach (x := x) (r := 0) (v := 0) (p := 1) (.start hb)
    (Finset.mem_singleton_self _) (by decide) (by
      intro a ha q hq
      obtain rfl : a = 0 := Finset.mem_singleton.mp ha
      fin_cases q <;> simp_all)
  refine ⟨Function.update (fun _ => []) 1 [0], ?_, Function.update_self ..⟩
  have hall : ({1, 0} : Finset (Fin 2)) = Finset.univ := by decide
  simpa only [bot_sup_eq, hall] using h
