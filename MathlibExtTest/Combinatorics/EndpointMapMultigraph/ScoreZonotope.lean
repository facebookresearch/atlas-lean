/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.ScoreZonotope
import Mathlib.Data.Fin.VecNotation

open EndpointMapMultigraph.ScoreZonotope Finset Polynomial

-- Two parallel 0--1 edges, the two other triangle edges, a loop at 0, and isolated vertex 3.
private abbrev u : Fin 5 → Fin 4 := ![0, 0, 1, 2, 0]
private abbrev v : Fin 5 → Fin 4 := ![1, 1, 2, 0, 0]
private abbrev S : Finset (Fin 5) := univ
example : checkForest u v {0, 1} = false ∧ checkForest u v {4} = false ∧
    checkForest u v {0, 2, 3} = false ∧ checkForest u v {1, 3} = true := by decide +kernel
-- Two parallel edge labels give dependent columns of the endpoint-map incidence matrix.
example : ¬ LinearIndepOn ℝ (fun e => (EndpointMapMultigraph.orientedIncidence v u).col e)
    (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
  rw [← graphic_independence, ← checkForest_spec]; decide +kernel
example : (ehrhart u v S).coeff 0 = 1 ∧ (ehrhart u v S).coeff 1 = 4 ∧
    (ehrhart u v S).coeff 2 = 5 := by simp only [coefficient_check]; decide +kernel
example (r : ℕ) (hr : 2 < r) : (ehrhart u v S).coeff r = 0 := by
  rw [coefficient_check, card_eq_zero, filter_eq_empty_iff]; intro T _ h
  have bound : ∀ T : Finset (Fin 5), checkForest u v T = true → T.card ≤ 2 := by decide +kernel
  exact (Nat.not_le_of_gt hr) (h.2 ▸ bound T h.1)
example : (points u v S 0).card = 1 ∧ (points u v S 1).card = 10 ∧ (points u v S 2).card = 29 := by
  decide +kernel
-- Compare the ten distinct indegree vectors to 32 orientations, including the loop choices.
example : (univ.image (indegree u v S 1)).card = 10 ∧
    Fintype.card ((e : ↥S) → Fin 1 → Bool) = 32 := by
  decide +kernel
-- There are 29 integer lattice points in the real double dilation, not 29 real points.
example : Nat.card {p : Fin 4 → ℤ // (fun i => (p i : ℝ)) ∈ zone u v S 2} = 29 := by
  let e := Equiv.subtypeEquivRight (lattice_points u v S 2)
  exact (Nat.card_congr e).trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel)
-- Deleting one parallel 0--1 edge leaves a triangle plus the loop. On contraction the
-- remaining 0--1 edge is a loop and the two edges to 2 become parallel: 29 = 19 + 2·5.
example : (points u v (S.erase 0) 2).card = 19 ∧
    (points ((fun i => if i = 1 then 0 else i) ∘ u) ((fun i => if i = 1 then 0 else i) ∘ v)
      (S.erase 0) 2).card = 5 := by decide +kernel
-- On a triangle the clockwise and counterclockwise orientations give the very same vector.
private abbrev t : Fin 3 → Fin 3 := ![0, 1, 2]
private abbrev h : Fin 3 → Fin 3 := ![1, 2, 0]
example : indegree t h univ 1 (fun _ _ => false) = indegree t h univ 1 (fun _ _ => true) ∧
    (univ.image (indegree t h univ 1)).card = 7 := by decide +kernel
