/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumLatencyWeightedTreesInstance) :
    minimumLatencyWeightedTreesDec (bitEncode i) = true ↔ WellFormed i ∧ MinimumLatencyWeightedTreesFeasible i := by
  simp [minimumLatencyWeightedTreesDec, bitDecode_bitEncode]

/-- `edgeLength` reads the length of the listed edge in either orientation, and is `0` for a
pair that is not listed. -/
example :
    edgeLength ((3, [(0, 1, 5)], 0, 0) : MinimumLatencyWeightedTreesInstance) s(0, 1) = 5 ∧
      edgeLength ((3, [(0, 1, 5)], 0, 0) : MinimumLatencyWeightedTreesInstance) s(1, 0) = 5 ∧
        edgeLength ((3, [(0, 1, 5)], 0, 0) : MinimumLatencyWeightedTreesInstance) s(1, 2) = 0 :=
  by decide

/-- A single root is visited at latency `0`. -/
example :
    minimumLatencyWeightedTreesDec
        (bitEncode ((1, [], 0, 0) : MinimumLatencyWeightedTreesInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, by simp, SimpleGraph.IsTree.of_subsingleton, by decide⟩,
    0, rfl, 0, .nil, fun u => by simp [Subsingleton.elim u 0], ?_⟩
  simp [walkLength]

/-- On the edge `0 - 1` of length `1` with root `0`, reaching `1` costs `1`, so the bound `0`
is not met. -/
example :
    minimumLatencyWeightedTreesDec
        (bitEncode ((2, [(0, 1, 1)], 0, 0) : MinimumLatencyWeightedTreesInstance)) = false := by
  have hf : ¬ MinimumLatencyWeightedTreesFeasible
      ((2, [(0, 1, 1)], 0, 0) : MinimumLatencyWeightedTreesInstance) := by
    rintro ⟨r, hr, v, W, hW, hK⟩
    obtain rfl : r = 0 := Fin.ext hr
    set P := W.takeUntil 1 (hW 1)
    have hlen : P.length ≠ 0 := fun h => absurd (SimpleGraph.Walk.eq_of_length_eq_zero h)
      (by decide)
    obtain ⟨e, he⟩ : ∃ e, e ∈ P.edges := by
      rw [← List.length_pos_iff_exists_mem, SimpleGraph.Walk.length_edges]
      omega
    have hedge := P.edges_subset_edgeSet he
    have h1 : edgeLength ((2, [(0, 1, 1)], 0, 0) : MinimumLatencyWeightedTreesInstance) e = 1 := by
      induction e using Sym2.ind with
      | _ u w =>
        fin_cases u <;> fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph] <;>
          decide
    have hP : 1 ≤ walkLength _ P := by
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := edgeLength ((2, [(0, 1, 1)], 0, 0) : MinimumLatencyWeightedTreesInstance)) he)
      unfold walkLength
      omega
    have := Finset.single_le_sum (f := fun u => walkLength _ (W.takeUntil u (hW u)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
    exact absurd (hP.trans (this.trans hK)) (by decide)
  simp [minimumLatencyWeightedTreesDec, bitDecode_bitEncode, hf]

/-- A root outside the vertex set is malformed. -/
example :
    minimumLatencyWeightedTreesDec
        (bitEncode ((1, [], 1, 0) : MinimumLatencyWeightedTreesInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], 1, 0) : MinimumLatencyWeightedTreesInstance) :=
    fun h => absurd h.2.2.2 (by decide)
  simp [minimumLatencyWeightedTreesDec, bitDecode_bitEncode, hw]

/-- An edge of length `0` is malformed. -/
example : ¬ WellFormed ((2, [(0, 1, 0)], 0, 0) : MinimumLatencyWeightedTreesInstance) :=
  fun h => absurd (h.2.1 _ (List.mem_singleton_self _)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumLatencyWeightedTreesDec [true] = false := by
  have h : bitDecode (α := MinimumLatencyWeightedTreesInstance) [true] = none := rfl
  simp [minimumLatencyWeightedTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees
