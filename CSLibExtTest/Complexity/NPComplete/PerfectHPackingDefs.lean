/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PerfectHPackingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PerfectHPacking

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open PartitionIntoIsomorphicSubgraphs (PartitionIntoIsomorphicSubgraphsInstance Graph Pattern
  PartitionIntoIsomorphicSubgraphsFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility of the
PARTITION INTO ISOMORPHIC SUBGRAPHS instance with the pattern. -/
example (m : ℕ) (hs : List (ℕ × ℕ)) (i : PerfectHPackingInstance) :
    perfectHPackingDec m hs (bitEncode i) = true ↔
      PartitionIntoIsomorphicSubgraphs.WellFormed (withPattern m hs i) ∧
        PartitionIntoIsomorphicSubgraphsFeasible (withPattern m hs i) := by
  simp [perfectHPackingDec, bitDecode_bitEncode]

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

/-- The PARTITION INTO ISOMORPHIC SUBGRAPHS instance pairs the graph with the pattern. -/
example : withPattern 3 [(0, 1), (1, 2)] ((3, [(0, 1), (1, 2), (0,
    2)]) : PerfectHPackingInstance) = (3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1, 2)]) :=
  rfl

/-- A repeated pattern edge is not a valid pattern. -/
example : ¬ ValidPattern 3 [(0, 1), (0, 1)] := fun h => absurd h.1.1 (by decide)

/-- The triangle with the pattern `P_3`. -/
private abbrev triP3 : PartitionIntoIsomorphicSubgraphsInstance := (3, [(0, 1), (1, 2), (0, 2)],
    3, [(0, 1), (1, 2)])

/-- Three isolated vertices with the pattern `P_3`. -/
private abbrev isoP3 : PartitionIntoIsomorphicSubgraphsInstance := (3, [], 3, [(0, 1), (1, 2)])

/-- With the pattern the path `P_3`, the triangle is one spanning copy of the path (copies need not
be induced): the decision problem accepts. -/
example : perfectHPackingDec 3 [(0, 1), (1, 2)] (bitEncode ((3, [(0, 1), (1, 2), (0,
    2)]) : PerfectHPackingInstance)) = true := by
  have hw : PartitionIntoIsomorphicSubgraphs.WellFormed
      (withPattern 3 [(0, 1), (1, 2)] ((3, [(0, 1), (1, 2), (0, 2)]) : PerfectHPackingInstance)) :=
    show PartitionIntoIsomorphicSubgraphs.WellFormed triP3 from
      ⟨by decide, by decide, 1, one_pos, rfl⟩
  have hf : PartitionIntoIsomorphicSubgraphsFeasible
      (withPattern 3 [(0, 1), (1, 2)] ((3, [(0, 1), (1, 2), (0,
          2)]) : PerfectHPackingInstance)) := by
    show PartitionIntoIsomorphicSubgraphsFeasible triP3
    refine one_block _ rfl fun a b h => ?_
    rw [Pattern, edgeGraph_adj] at h
    rw [Graph, edgeGraph_adj]
    fin_cases a <;> fin_cases b <;> simp_all
  simp [perfectHPackingDec, bitDecode_bitEncode, hw, hf]

/-- With the pattern `P_3`, three isolated vertices hold no copy: the decision problem rejects. -/
example : PartitionIntoIsomorphicSubgraphs.WellFormed (withPattern 3 [(0, 1), (1, 2)] ((3,
    []) : PerfectHPackingInstance)) ∧
    perfectHPackingDec 3 [(0, 1), (1, 2)] (bitEncode ((3,
        []) : PerfectHPackingInstance)) = false := by
  have hf : ¬ PartitionIntoIsomorphicSubgraphsFeasible (withPattern 3 [(0, 1), (1, 2)] ((3,
      []) : PerfectHPackingInstance)) := by
    show ¬ PartitionIntoIsomorphicSubgraphsFeasible isoP3
    exact isolated_not_feasible _ 0 (fun w h => by simp [Graph, edgeGraph_adj] at h)
      fun c => ⟨if c = 1 then 0 else 1, by
        rw [Pattern, edgeGraph_adj]
        fin_cases c <;> decide⟩
  exact ⟨show PartitionIntoIsomorphicSubgraphs.WellFormed isoP3 from
    ⟨by decide, by decide, 1, one_pos, rfl⟩, by simp [perfectHPackingDec, bitDecode_bitEncode, hf]⟩

/-- Four vertices are not a multiple of the three pattern vertices. -/
example : ¬ PartitionIntoIsomorphicSubgraphs.WellFormed
    (withPattern 3 [(0, 1), (1, 2)] ((4, [(0, 1), (1, 2)]) : PerfectHPackingInstance)) := by
  rintro ⟨-, -, q, -, hq⟩
  change 4 = q * 3 at hq
  omega

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : perfectHPackingDec 3 [(0, 1), (1, 2)] [true] = false := by
  have h : bitDecode (α := PerfectHPackingInstance) [true] = none := rfl
  simp [perfectHPackingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PerfectHPacking
