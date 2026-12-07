/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedPathGraphsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirectedPathGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathUndirectedPathGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathUndirectedPathGraphsDec, bitDecode_bitEncode]

private theorem adj_iff (i : HamiltonianPathUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : HamiltonianPathUndirectedInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- The path `0 - 1 - 2`. -/
private abbrev p3 : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2)])

/-- The star with center `0` and leaves `1`, `2`, `3`. -/
private abbrev star : HamiltonianPathUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3)])

private theorem p3_base : HamiltonianPathUndirected.WellFormed p3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem star_base : HamiltonianPathUndirected.WellFormed star := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

/-- The path `0, 1, 2` is a Hamiltonian path of `p3`. -/
private theorem p3_feasible : HamiltonianPathUndirectedFeasible p3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- Every ordering of the four vertices of the star puts two leaves next to each other. -/
private theorem star_infeasible : ¬ HamiltonianPathUndirectedFeasible star := by
  rintro ⟨path, hnd, hlen, -, hadj⟩
  match path, hlen with
  | [a, b, c, d], _ =>
    have h0 := hadj 0 (by simp)
    have h1 := hadj 1 (by simp)
    have h2 := hadj 2 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
    clear hadj
    revert a b c d
    decide

/-- `p3` is the intersection graph of the paths `{0}`, `{0, 1}` and `{1}` of the tree with
two vertices. -/
private theorem p3_pathGraph :
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (Graph p3) := by
  have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := SimpleGraph.pathGraph_adj.2 (by decide)
  refine ⟨2, SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph_add_one 1,
    ![{0}, {0, 1}, {1}], fun v => ?_, by decide⟩
  fin_cases v
  · exact ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  · refine ⟨0, 1, .cons h01 .nil, by rw [SimpleGraph.Walk.isPath_def]; simp,
    by ext x; fin_cases x <;> simp⟩
  · exact ⟨1, 1, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩

/-- The star is the intersection graph of the whole path `{0, 1, 2}` (the center) and its three
vertices (the leaves) in the tree `0 - 1 - 2`. -/
private theorem star_pathGraph :
    DominatingSetUndirectedPathGraphs.IsUndirectedPathGraph (Graph star) := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := SimpleGraph.pathGraph_adj.2 (by decide)
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := SimpleGraph.pathGraph_adj.2 (by decide)
  refine ⟨3, SimpleGraph.pathGraph 3, SimpleGraph.isTree_pathGraph_add_one 2,
    ![{0, 1, 2}, {0}, {1}, {2}], fun v => ?_, by decide⟩
  fin_cases v
  · refine ⟨0, 2, .cons h01 (.cons h12 .nil), by rw [SimpleGraph.Walk.isPath_def]; simp,
      by ext x; fin_cases x <;> simp⟩
  · exact ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  · exact ⟨1, 1, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  · exact ⟨2, 2, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩

/-- The decision problem accepts the path `0 - 1 - 2`. -/
example : hamiltonianPathUndirectedPathGraphsDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨p3_base, p3_pathGraph⟩
  simp [hamiltonianPathUndirectedPathGraphsDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The star is a well-formed undirected path graph without a Hamiltonian path: rejected. -/
example : hamiltonianPathUndirectedPathGraphsDec (bitEncode star) = false := by
  have hw : WellFormed star := ⟨star_base, star_pathGraph⟩
  simp [hamiltonianPathUndirectedPathGraphsDec, bitDecode_bitEncode, hw, star_infeasible]

/-- An edge to the missing vertex `2` is malformed, although the path `0, 1` survives. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 2)]) : HamiltonianPathUndirectedInstance) :=
  fun h => absurd h.1 (by unfold HamiltonianPathUndirected.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathUndirectedPathGraphsDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathUndirectedPathGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirectedPathGraphs
