/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPGDefs

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesBZeroCPGDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesBZeroCPGDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`; bound `K`. -/
private abbrev oneEdge (K : ℕ) : PartitionIntoCliquesInstance := (2, [(0, 1)], K)

/-- Two vertices without an edge; bound `1`. -/
private abbrev noEdge : PartitionIntoCliquesInstance := (2, [], 1)

/-- The two vertices of `oneEdge` are adjacent. -/
private theorem oneEdge_adj (K : ℕ) : (Graph (oneEdge K)).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge is a `B₀-CPG` graph: the horizontal segments from `(0, 0)` to `(1, 0)` and from
`(1, 0)` to `(2, 0)` touch at an endpoint and share no interior point. -/
private theorem oneEdge_cpg (K : ℕ) : IsBZeroCPG (Graph (oneEdge K)) := by
  refine ⟨fun v => (((v : ℕ), 0), ((v : ℕ) + 1, 0)), fun v => ⟨?_, Or.inr rfl⟩, ?_, ?_⟩
  · simp only [Prod.mk_lt_mk]
    omega
  · intro u v huv
    ext ⟨x, y⟩
    simp only [interiorPoints, double, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_le_mk, Prod.mk.injEq,
      Set.mem_empty_iff_false, iff_false]
    have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    omega
  · intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact iff_of_true (oneEdge_adj K) ⟨(1, 0), by simp [Prod.mk_le_mk]⟩
    · exact iff_of_true (oneEdge_adj K).symm ⟨(1, 0), by simp [Prod.mk_le_mk]⟩
    · exact absurd rfl huv

/-- One clique holds both vertices of the edge. -/
private theorem oneEdge_feasible (K : ℕ) (hK : 1 ≤ K) :
    PartitionIntoCliquesFeasible (oneEdge K) := by
  refine ⟨1, hK, fun _ => 0, fun j a _ b _ hab => ?_⟩
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact oneEdge_adj K
  · exact (oneEdge_adj K).symm
  · exact absurd rfl hab

/-- The decision problem accepts the encoding of `oneEdge 1`. -/
example : partitionIntoCliquesBZeroCPGDec (bitEncode (oneEdge 1)) = true :=
  (dec_bitEncode _).2
    ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, oneEdge_cpg 1⟩, oneEdge_feasible 1 le_rfl⟩

/-- Two non-adjacent vertices are a `B₀-CPG` graph (segments from `(0, 0)` to `(1, 0)` and from
`(3, 0)` to `(4, 0)`), but one clique cannot hold both. -/
example : WellFormed noEdge ∧ partitionIntoCliquesBZeroCPGDec (bitEncode noEdge) = false := by
  have hcpg : IsBZeroCPG (Graph noEdge) := by
    refine ⟨fun v => ((3 * (v : ℕ), 0), (3 * (v : ℕ) + 1, 0)), fun v => ⟨?_, Or.inr rfl⟩, ?_, ?_⟩
    · simp only [Prod.mk_lt_mk]
      omega
    · intro u v huv
      ext ⟨x, y⟩
      simp only [interiorPoints, double, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Icc,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_le_mk, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false]
      have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
      omega
    · intro u v huv
      refine iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
      rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3, h4⟩
      simp only [Prod.mk_le_mk] at h1 h2 h3 h4
      have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
      omega
  have hf : ¬ PartitionIntoCliquesFeasible noEdge := by
    rintro ⟨k, hk, c, hc⟩
    have hk' : k ≤ 1 := hk
    have h01 : c 0 = c 1 := by
      have := (c 0).isLt
      have := (c 1).isLt
      rw [Fin.ext_iff]
      omega
    have := hc (c 0) (show c 0 = c 0 from rfl) h01.symm (by decide)
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨⟨by unfold PartitionIntoCliques.WellFormed; decide, hcpg⟩, by
    simp [partitionIntoCliquesBZeroCPGDec, bitDecode_bitEncode, hf]⟩

/-- Malformed: the bound `3` exceeds the number of vertices. The graph is `B₀-CPG` and one
clique covers it, so only the parent's `K ≤ |V|` rejects the instance. -/
example : IsBZeroCPG (Graph (oneEdge 3)) ∧ PartitionIntoCliquesFeasible (oneEdge 3) ∧
    partitionIntoCliquesBZeroCPGDec (bitEncode (oneEdge 3)) = false := by
  have hw : ¬ WellFormed (oneEdge 3) := fun h => absurd h.1.2.2 (by decide)
  exact ⟨oneEdge_cpg 3, oneEdge_feasible 3 (by decide), by
    simp [partitionIntoCliquesBZeroCPGDec, bitDecode_bitEncode, hw]⟩

/-- For a box that is not a segment, `interiorPoints` still removes only the two corners: from
`(0, 0)` to `(1, 1)` it contains `(0, 1)` on the refined grid. -/
example : (0, 1) ∈ interiorPoints ((0, 0), (1, 1)) := by
  simp [interiorPoints, double]

/-- Crossing segments share an interior point: the horizontal one from `(0, 1)` to `(2, 1)` and
the vertical one from `(1, 0)` to `(1, 2)` both pass through `(2, 2)` on the refined grid. -/
example : (interiorPoints ((0, 1), (2, 1)) ∩ interiorPoints ((1, 0), (1, 2))).Nonempty :=
  ⟨(2, 2), by simp [interiorPoints, double]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : partitionIntoCliquesBZeroCPGDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesBZeroCPGDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesBZeroCPG
