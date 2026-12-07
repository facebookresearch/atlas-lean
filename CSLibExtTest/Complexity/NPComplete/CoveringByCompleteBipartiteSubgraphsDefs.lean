/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CoveringByCompleteBipartiteSubgraphsInstance) :
    coveringByCompleteBipartiteSubgraphsDec (bitEncode i) = true ↔ WellFormed i ∧ CoveringByCompleteBipartiteSubgraphsFeasible i := by
  simp [coveringByCompleteBipartiteSubgraphsDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, with bound `1`. -/
private abbrev edge : CoveringByCompleteBipartiteSubgraphsInstance := (2, [(0, 1)], 1)

/-- The triangle on `0, 1, 2`, with bound `1`. -/
private abbrev triangle : CoveringByCompleteBipartiteSubgraphsInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], 1)

/-- The sides `{0}` and `{1}` cover the single edge. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) :
    CoveringByCompleteBipartiteSubgraphsFeasible
      ((2, [(0, 1)], K) : CoveringByCompleteBipartiteSubgraphsInstance) := by
  refine ⟨1, hK, fun _ => {0}, fun _ => {1}, fun _ => ?_, fun u v h => ⟨0, ?_⟩⟩
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- One complete bipartite subgraph cannot cover the triangle: no vertex lies on both sides, as
it is not adjacent to itself, so the three edges would 2-color the triangle. -/
private theorem triangle_not_feasible :
    ¬ CoveringByCompleteBipartiteSubgraphsFeasible triangle := by
  rintro ⟨k, hk, A, B, hc, hcov⟩
  obtain ⟨j, h01⟩ := hcov 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨j₁, h12⟩ := hcov 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨j₂, h02⟩ := hcov 0 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have hk1 : k = 1 := by have := j.isLt; change k ≤ 1 at hk; omega
  subst hk1
  rw [Subsingleton.elim j₁ j] at h12
  rw [Subsingleton.elim j₂ j] at h02
  have hboth : ∀ v, v ∈ A j → v ∈ B j → False := fun v ha hb =>
    (Graph triangle).irrefl (hc j ha hb)
  have := hboth 0
  have := hboth 1
  have := hboth 2
  tauto

/-- The decision problem accepts the encoding of the single edge. -/
example : coveringByCompleteBipartiteSubgraphsDec (bitEncode edge) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, edge_feasible 1 le_rfl⟩

/-- It rejects the encoding of the triangle, a well-formed instance that needs two complete
bipartite subgraphs. -/
example : WellFormed triangle ∧
    coveringByCompleteBipartiteSubgraphsDec (bitEncode triangle) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [coveringByCompleteBipartiteSubgraphsDec, bitDecode_bitEncode, triangle_not_feasible]⟩

/-- It rejects a malformed feasible instance: the bound `2` exceeds the single edge, and only the
requirement `K ≤ |E|` rejects it. -/
example : CoveringByCompleteBipartiteSubgraphsFeasible
      ((2, [(0, 1)], 2) : CoveringByCompleteBipartiteSubgraphsInstance) ∧
    coveringByCompleteBipartiteSubgraphsDec
      (bitEncode ((2, [(0, 1)], 2) : CoveringByCompleteBipartiteSubgraphsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2) : CoveringByCompleteBipartiteSubgraphsInstance) := by
    unfold WellFormed; decide
  exact ⟨edge_feasible 2 (by decide), by
    simp [coveringByCompleteBipartiteSubgraphsDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: an endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 2)], 1) : CoveringByCompleteBipartiteSubgraphsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : coveringByCompleteBipartiteSubgraphsDec [true] = false := by
  have h : bitDecode (α := CoveringByCompleteBipartiteSubgraphsInstance) [true] = none := rfl
  simp [coveringByCompleteBipartiteSubgraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.CoveringByCompleteBipartiteSubgraphs
