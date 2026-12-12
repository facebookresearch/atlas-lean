/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoIsomorphicSubgraphsInstance) :
    partitionIntoIsomorphicSubgraphsDec (bitEncode i) = true ↔ WellFormed i ∧
        PartitionIntoIsomorphicSubgraphsFeasible i := by
  simp [partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph is membership of either orientation. -/
private theorem edgeGraph_adj (n : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
  SimpleGraph.fromRel_adj _ _ _

/-- With one block, the identity onto the whole vertex set is a bijective homomorphism whenever
every pattern edge is a graph edge. -/
private theorem one_block (i : PartitionIntoIsomorphicSubgraphsInstance) (hm : i.2.2.1 = i.1)
    (hadj : ∀ a b : Fin i.2.2.1, (Pattern i).Adj a b →
        (Graph i).Adj (Fin.cast hm a) (Fin.cast hm b)) :
    PartitionIntoIsomorphicSubgraphsFeasible i := by
  refine ⟨1, one_pos, fun _ => 0, fun k => ⟨⟨fun a => ⟨Fin.cast hm a, Subsingleton.elim _ _⟩,
    fun h => hadj _ _ h⟩, fun a b h => ?_, fun v => ⟨Fin.cast hm.symm v.1, ?_⟩⟩⟩
  · have : (Fin.cast hm a : ℕ) = Fin.cast hm b := congrArg (fun x => (x.1 : ℕ)) h
    exact Fin.ext (by simpa using this)
  · apply Subtype.ext
    apply Fin.ext
    rfl

/-- A vertex with no neighbour is the image of some pattern vertex,
    which has a neighbour whose image
would be adjacent to it: if no pattern vertex is isolated, the instance is infeasible. -/
private theorem isolated_not_feasible (i : PartitionIntoIsomorphicSubgraphsInstance) (v : Fin i.1)
    (hv : ∀ w, ¬ (Graph i).Adj v w)
    (hP : ∀ c, ∃ d, (Pattern i).Adj c d) : ¬ PartitionIntoIsomorphicSubgraphsFeasible i := by
  rintro ⟨q, -, P, hφ⟩
  obtain ⟨φ, hb⟩ := hφ (P v)
  obtain ⟨c, hc⟩ := hb.2 ⟨v, rfl⟩
  obtain ⟨d, hd⟩ := hP c
  have h := φ.map_adj hd
  rw [hc] at h
  exact hv _ h

/-- The edge `K_2` is one copy of itself: the decision problem accepts. -/
example : partitionIntoIsomorphicSubgraphsDec (bitEncode ((2, [(0, 1)], 2, [(0,
    1)]) : PartitionIntoIsomorphicSubgraphsInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : PartitionIntoIsomorphicSubgraphsInstance) :=
    ⟨by decide, by decide, 1, one_pos, rfl⟩
  have hf : PartitionIntoIsomorphicSubgraphsFeasible ((2, [(0, 1)], 2, [(0,
      1)]) : PartitionIntoIsomorphicSubgraphsInstance) :=
    one_block _ rfl fun a b h => h
  simp [partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 - 1 - 2` plus the isolated vertex `3` has four vertices, two copies of `K_2` in
size, but `3` has no partner: the decision problem rejects. -/
example : WellFormed ((4, [(0, 1), (1, 2)], 2, [(0,
    1)]) : PartitionIntoIsomorphicSubgraphsInstance) ∧
    partitionIntoIsomorphicSubgraphsDec (bitEncode ((4, [(0, 1), (1, 2)], 2, [(0,
        1)]) : PartitionIntoIsomorphicSubgraphsInstance)) = false := by
  have hf : ¬ PartitionIntoIsomorphicSubgraphsFeasible ((4, [(0, 1), (1, 2)], 2, [(0,
      1)]) : PartitionIntoIsomorphicSubgraphsInstance) :=
    isolated_not_feasible _ 3 (fun w h => by
      rw [Graph, edgeGraph_adj] at h
      fin_cases w <;> simp_all) fun c => ⟨1 - c, by
        rw [Pattern, edgeGraph_adj]
        fin_cases c <;> decide⟩
  exact ⟨⟨by decide, by decide, 2, two_pos, rfl⟩, by simp [partitionIntoIsomorphicSubgraphsDec,
      bitDecode_bitEncode, hf]⟩

/-- The empty graph is one copy of the empty pattern: accepted. -/
example : partitionIntoIsomorphicSubgraphsDec (bitEncode ((0, [], 0,
    []) : PartitionIntoIsomorphicSubgraphsInstance)) = true := by
  have hw : WellFormed ((0, [], 0, []) : PartitionIntoIsomorphicSubgraphsInstance) := ⟨by decide,
      by decide, 1, one_pos, rfl⟩
  have hf : PartitionIntoIsomorphicSubgraphsFeasible ((0, [], 0,
      []) : PartitionIntoIsomorphicSubgraphsInstance) :=
    one_block _ rfl fun a => a.elim0
  simp [partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode, hw, hf]

/-- Three vertices are not a multiple of the two pattern vertices. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 2, [(0,
    1)]) : PartitionIntoIsomorphicSubgraphsInstance) := by
  rintro ⟨-, -, q, -, hq⟩
  change 3 = q * 2 at hq
  omega

/-- A repeated edge in `G` is malformed, though the edge is still one copy of `K_2`: the decision
problem rejects it. -/
example : PartitionIntoIsomorphicSubgraphsFeasible ((2, [(0, 1), (0, 1)], 2, [(0,
    1)]) : PartitionIntoIsomorphicSubgraphsInstance) ∧
    partitionIntoIsomorphicSubgraphsDec (bitEncode ((2, [(0, 1), (0, 1)], 2, [(0,
        1)]) : PartitionIntoIsomorphicSubgraphsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2, [(0,
      1)]) : PartitionIntoIsomorphicSubgraphsInstance) := fun h =>
    absurd h.1 (by decide)
  refine ⟨one_block _ rfl fun a b h => ?_, by simp [partitionIntoIsomorphicSubgraphsDec,
      bitDecode_bitEncode, hw]⟩
  rw [Pattern, edgeGraph_adj] at h
  rw [Graph, edgeGraph_adj]
  simpa using h

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoIsomorphicSubgraphsDec [true] = false := by
  have h : bitDecode (α := PartitionIntoIsomorphicSubgraphsInstance) [true] = none := rfl
  simp [partitionIntoIsomorphicSubgraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
