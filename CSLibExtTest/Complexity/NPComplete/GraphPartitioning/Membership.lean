/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphPartitioning.Membership

/-!
# GRAPH PARTITIONING membership tests

The verifier that `graphPartitioning_mem_NP` provides accepts a bounded certificate for three
yes-instances: a two-vertex weighted graph `(2, [2, 3], [(0, 1, 4)], 3, 4)` (where separating the
two vertices meets both bounds), a three-vertex weighted graph
`(3, [2, 2, 3], [(0, 1, 5), (1, 2, 2)], 4, 2)` (where vertices `0` and `1` share a block of weight
`4` and only the length-`2` edge is cut), and the empty graph `(0, [], [], 1, 1)`. It rejects
every bounded certificate when the cut bound is tightened to `3` on the two-vertex graph, when an
edge is listed in both orientations, when an edge is a self-loop, when a vertex has weight `0`,
when the weight list does not match the vertex count, and on a truncated encoding `[true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphPartitioning.Membership

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

private theorem accepts_encoding (i : GraphPartitioningInstance) :
    graphPartitioningDec (bitEncode i) = true ↔
      WellFormed i ∧ GraphPartitioningFeasible i := by
  simp [graphPartitioningDec, bitDecode_bitEncode]

/-- Two vertices of weights `2` and `3` joined by an edge of length `4`, with `K = 3` and `J = 4`:
placing the vertices in separate blocks gives block weights `2, 3 ≤ 3` and cut length `4 ≤ 4`. -/
private theorem split_pair : graphPartitioningDec (bitEncode
    ((2, [2, 3], [(0, 1, 4)], 3, 4) : GraphPartitioningInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun v => v, fun b => ?_, by simp⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- Three vertices of weights `2, 2, 3` with edges `(0, 1)` of length `5` and `(1, 2)` of length
`2`, with `K = 4` and `J = 2`: placing `{0, 1}` in block `0` (weight `4`) and `{2}` in block `1`
(weight `3`) cuts only `(1, 2)` of length `2`. -/
private theorem three_vertices : graphPartitioningDec (bitEncode
    ((3, [2, 2, 3], [(0, 1, 5), (1, 2, 2)], 4, 2) : GraphPartitioningInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by unfold WellFormed; decide,
    fun v => if v = 2 then 1 else 0, fun b => ?_, by simp⟩
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  split_ifs <;> subst_vars <;> simp_all

/-- The empty graph with positive bounds `K = 1` and `J = 1` is a yes-instance. -/
private theorem empty_graph : graphPartitioningDec (bitEncode
    ((0, [], [], 1, 1) : GraphPartitioningInstance)) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, fun _ => 0, fun _ => by simp, by simp⟩

/-- With `K = 3` and `J = 3`, putting both vertices in one block gives weight `5 > 3`, while
separating them cuts the edge of length `4 > 3`. -/
private theorem infeasible_cut : graphPartitioningDec (bitEncode
    ((2, [2, 3], [(0, 1, 4)], 3, 3) : GraphPartitioningInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨-, c, hK, hJ⟩
  by_cases h : c 0 = c 1
  · have := hK (c 0)
    simp [Finset.sum_filter, Finset.sum_range_succ, h] at this
  · simp [h] at hJ

/-- Listing an edge in both orientations makes the instance malformed. -/
private theorem reversed_edge : graphPartitioningDec (bitEncode
    ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 2) : GraphPartitioningInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd h (by unfold WellFormed; decide)

/-- A self-loop makes the instance malformed. -/
private theorem self_loop : graphPartitioningDec (bitEncode
    ((2, [1, 1], [(0, 0, 1)], 2, 1) : GraphPartitioningInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd h (by unfold WellFormed; decide)

/-- A vertex of weight `0` makes the instance malformed. -/
private theorem zero_weight : graphPartitioningDec (bitEncode
    ((1, [0], [], 1, 1) : GraphPartitioningInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd h (by unfold WellFormed; decide)

/-- Two weights for one vertex make the instance malformed. -/
private theorem extra_weight : graphPartitioningDec (bitEncode
    ((1, [1, 1], [], 2, 1) : GraphPartitioningInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, accepts_encoding]
  rintro ⟨h, -⟩
  exact absurd h (by unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
private theorem truncated : graphPartitioningDec [true] = false := by
  have h : bitDecode (α := GraphPartitioningInstance) [true] = none := rfl
  simp [graphPartitioningDec, h]

/-- The verifier given by `graphPartitioning_mem_NP` accepts a bounded certificate for all three
yes-instances and rejects every bounded certificate of the six no-instances. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((2, [2, 3], [(0, 1, 4)], 3, 4) : GraphPartitioningInstance)).length ∧
      R (bitEncode ((2, [2, 3], [(0, 1, 4)], 3, 4) : GraphPartitioningInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((3, [2, 2, 3], [(0, 1, 5), (1, 2, 2)], 4, 2) :
        GraphPartitioningInstance)).length ∧
      R (bitEncode ((3, [2, 2, 3], [(0, 1, 5), (1, 2, 2)], 4, 2) :
        GraphPartitioningInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((0, [], [], 1, 1) : GraphPartitioningInstance)).length ∧
      R (bitEncode ((0, [], [], 1, 1) : GraphPartitioningInstance), w) = true) ∧
    ∀ x ∈ [bitEncode ((2, [2, 3], [(0, 1, 4)], 3, 3) : GraphPartitioningInstance),
        bitEncode ((2, [1, 1], [(0, 1, 1), (1, 0, 1)], 2, 2) : GraphPartitioningInstance),
        bitEncode ((2, [1, 1], [(0, 0, 1)], 2, 1) : GraphPartitioningInstance),
        bitEncode ((1, [0], [], 1, 1) : GraphPartitioningInstance),
        bitEncode ((1, [1, 1], [], 2, 1) : GraphPartitioningInstance), [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := graphPartitioning_mem_NP
  refine ⟨p, R, hR, (h _).mp split_pair, (h _).mp three_vertices, (h _).mp empty_graph,
    fun x hx w hw => ?_⟩
  have hno : graphPartitioningDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [infeasible_cut, reversed_edge, self_loop, zero_weight, extra_weight, truncated]
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hno] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.GraphPartitioning.Membership
