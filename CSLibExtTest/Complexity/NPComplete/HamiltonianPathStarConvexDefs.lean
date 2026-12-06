/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianPathStarConvexDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathStarConvex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph
  HamiltonianPathUndirectedFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianPathUndirectedInstance) :
    hamiltonianPathStarConvexDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  simp [hamiltonianPathStarConvexDec, bitDecode_bitEncode]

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

/-- The triangle on `0, 1, 2`. -/
private abbrev k3 : HamiltonianPathUndirectedInstance :=
  (3, [(0, 1), (1, 2), (0, 2)])

private theorem p3_base : HamiltonianPathUndirected.WellFormed p3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem star_base : HamiltonianPathUndirected.WellFormed star := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

private theorem k3_base : HamiltonianPathUndirected.WellFormed k3 := by
  unfold HamiltonianPathUndirected.WellFormed; decide +kernel

/-- The path `0, 1, 2` is a Hamiltonian path of `p3`. -/
private theorem p3_feasible : HamiltonianPathUndirectedFeasible p3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- The path `0, 1, 2` is a Hamiltonian path of the triangle. -/
private theorem k3_feasible : HamiltonianPathUndirectedFeasible k3 := by
  refine ⟨[0, 1, 2], by decide, rfl, by decide, ?_⟩
  intro j h
  have hj : j < 2 := by simp at h; omega
  interval_cases j <;> simp only [List.getElem_cons_succ, List.getElem_cons_zero] <;> decide

/-- With `X = {1}` and center `1`, every vertex outside `X` sees a part of `X` that has at most
one vertex, which is connected. -/
private theorem p3_starConvex : FeedbackVertexSetStarConvex.IsStarConvex (Graph p3) := by
  refine ⟨{x | x = 1}, ?_, ⟨⟨1, rfl⟩, fun y _ a b => ?_⟩⟩
  · intro u w h
    rw [adj_iff] at h
    simp only [Set.mem_ofPred_eq]
    revert u w
    decide
  · have : a = b := Subtype.ext (Subtype.ext (a.1.2.trans b.1.2.symm))
    rw [this]

/-- With `X = {0}` and center `0`, every vertex outside `X` sees a part of `X` that has at most
one vertex, which is connected. -/
private theorem star_starConvex : FeedbackVertexSetStarConvex.IsStarConvex (Graph star) := by
  refine ⟨{x | x = 0}, ?_, ⟨⟨0, rfl⟩, fun y _ a b => ?_⟩⟩
  · intro u w h
    rw [adj_iff] at h
    simp only [Set.mem_ofPred_eq]
    revert u w
    decide
  · have : a = b := Subtype.ext (Subtype.ext (a.1.2.trans b.1.2.symm))
    rw [this]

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

/-- The decision problem accepts the path `0 - 1 - 2`. -/
example : hamiltonianPathStarConvexDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨p3_base, p3_starConvex⟩
  simp [hamiltonianPathStarConvexDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The star is a well-formed star convex instance without a Hamiltonian path: rejected. -/
example : hamiltonianPathStarConvexDec (bitEncode star) = false := by
  have hw : WellFormed star := ⟨star_base, star_starConvex⟩
  simp [hamiltonianPathStarConvexDec, bitDecode_bitEncode, hw, star_infeasible]

/-- The triangle has a Hamiltonian path, but no side `X` puts exactly one end of each of its
three edges in `X`, so it is not star convex bipartite: the problem rejects it. -/
example : HamiltonianPathUndirected.WellFormed k3 ∧ HamiltonianPathUndirectedFeasible k3 ∧
    hamiltonianPathStarConvexDec (bitEncode k3) = false := by
  have hw : ¬ WellFormed k3 := by
    rintro ⟨-, X, hX, -⟩
    have h01 := hX 0 1 (by decide)
    have h12 := hX 1 2 (by decide)
    have h02 := hX 0 2 (by decide)
    tauto
  exact ⟨k3_base, k3_feasible,
    by simp [hamiltonianPathStarConvexDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianPathStarConvexDec [true] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [true] = none := rfl
  simp [hamiltonianPathStarConvexDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathStarConvex
