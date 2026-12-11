/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DegreePowerBounds
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

-- Two universal vertices and three independent vertices. This connected extremizer is
-- neither a star nor regular and is not a clique together with isolates.
private abbrev splitGraph := SimpleGraph.fromRel (fun u v : Fin 5 => u < 2 ∨ v < 2)

private lemma vertexDegrees (v : Fin 5) : splitGraph.degree v = ![4, 4, 2, 2, 2] v := by
  revert v; simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide +kernel

private lemma universal (v : Fin 5) : splitGraph.IsUniversal v ↔ v < 2 :=
  (by decide +kernel : ∀ v, (∀ w, v ≠ w → splitGraph.Adj v w) ↔ v < 2) v

private lemma connected : splitGraph.Connected :=
  Connected.of_isUniversal ((universal 0).mpr (by decide))

-- For every positive real exponent the split host really satisfies the equality, including
-- nonintegral exponents; use the structural direction of the theorem, not a numerical fit.
example (k : ℝ) (hk : 0 < k) :
    let s := (splitGraph.maxDegree : ℝ) ^ k - (splitGraph.minDegree : ℝ) ^ k
    splitGraph.degreePowerSum (k + 1) = (2 * splitGraph.edgeFinset.card / 5 : ℝ) *
      (splitGraph.degreePowerSum k + (5 - 1 : ℝ) * s) - s / 5 * splitGraph.degreePowerSum 2 := by
  apply (connected.degreePowerSum_le_with_equality splitGraph k hk).2.mpr
  refine Or.inr ⟨{0, 1}, ⟨0, by decide⟩, ?_, ?_⟩
  · intro v hv; apply (universal v).mpr
    exact (by decide : ∀ v : Fin 5, v ∈ ({0, 1} : Finset _) → v < 2) v hv
  · intro a ha b hb _
    have bound := (by decide : ∀ x : Fin 5, x ∉ ({0,1} : Finset _) → 2 ≤ x)
    have aa := bound a ha; have bb := bound b hb
    simp [splitGraph, fromRel_adj, not_lt.mpr aa, not_lt.mpr bb]

-- The degree-square bound gives 44 here, strictly better than de Caen's 45.5. The ordinary
-- Laplacian second spectral moment is 58, since the seven edges add 14 to that degree sum.
example : (∑ i, (splitGraph.degree i : ℝ) ^ 2) = 44 ∧
    (∑ i, ((splitGraph.isHermitian_lapMatrix ℝ).eigenvalues i)^2) = 58 := by
  have d2 : (∑ i, (splitGraph.degree i : ℝ) ^ 2) = 44 := by
    simp_rw [vertexDegrees]; norm_num [Fin.sum_univ_succ]
  have m : splitGraph.edgeFinset.card = 7 := by
    have e := splitGraph.sum_degrees_eq_twice_card_edges
    simp_rw [vertexDegrees] at e; norm_num [Fin.sum_univ_succ] at e; omega
  refine ⟨d2, ?_⟩
  rw [(splitGraph.sum_sq_lapMatrix_eigenvalues_eq_and_le (by decide)).1, d2, m]; norm_num

-- On the five-vertex path the refined square bound is 16, strictly above the actual 14.
example : let G := pathGraph 5
    let s := (G.maxDegree : ℝ) - G.minDegree
    (∑ v, (G.degree v : ℝ)^2) < (2 * G.edgeFinset.card *
      (2 * G.edgeFinset.card + (5 - 1 : ℝ) * s)) / (5 + s) := by
  have d (i : Fin 5) : (pathGraph 5).degree i = ![1, 2, 2, 2, 1] i :=
    (by decide +kernel : ∀ i : Fin 5, (pathGraph 5).degree i = ![1, 2, 2, 2, 1] i) i
  have m : (pathGraph 5).edgeFinset.card = 4 := by
    have e := (pathGraph 5).sum_degrees_eq_twice_card_edges
    simp_rw [d] at e; norm_num [Fin.sum_univ_succ] at e; omega
  dsimp only
  rw [m, show (pathGraph 5).maxDegree = 2 by decide +kernel,
    show (pathGraph 5).minDegree = 1 by decide +kernel]
  simp_rw [d]; norm_num [Fin.sum_univ_succ]

-- De Caen does not require connectivity. A triangle together with an isolated vertex
-- attains its upper bound even though its degrees are not constant.
private abbrev triangleAndIsolate := SimpleGraph.fromRel (fun i j : Fin 4 => i ≠ 3 ∧ j ≠ 3)

example : (∑ v, (triangleAndIsolate.degree v : ℝ) ^ 2) = triangleAndIsolate.edgeFinset.card *
    (2 * triangleAndIsolate.edgeFinset.card / (4 - 1 : ℝ) + 4 - 2) := by
  have d (i : Fin 4) : triangleAndIsolate.degree i = ![2, 2, 2, 0] i := by
    revert i; simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; decide +kernel
  have m : triangleAndIsolate.edgeFinset.card = 3 := by
    have h := triangleAndIsolate.sum_degrees_eq_twice_card_edges
    simp_rw [d] at h; norm_num [Fin.sum_univ_succ] at h; omega
  rw [m]; simp_rw [d]; norm_num [Fin.sum_univ_succ]
