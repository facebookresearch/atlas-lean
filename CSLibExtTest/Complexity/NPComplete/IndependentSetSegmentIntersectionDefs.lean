/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetSegmentIntersectionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetSegmentIntersection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SegmentIntersectionClique (SegmentIntersectionCliqueInstance Graph Seg toPoint segPoints)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : SegmentIntersectionCliqueInstance) :
    independentSetSegmentIntersectionDec (bitEncode i) = true ↔
      SegmentIntersectionClique.WellFormed i ∧ IndependentSetSegmentIntersectionFeasible i := by
  simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode]

/-- A point of a segment, given by its parameter `t`. -/
private theorem mem_seg (σ : Seg) (t : ℝ) (p : ℝ × ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : p.1 = (toPoint σ.1).1 + t * ((toPoint σ.2).1 - (toPoint σ.1).1))
    (hy : p.2 = (toPoint σ.1).2 + t * ((toPoint σ.2).2 - (toPoint σ.1).2)) :
    p ∈ segPoints σ :=
  ⟨t, h0, h1, hx, hy⟩

/-- On a horizontal segment every point has the endpoints' `y`-coordinate. -/
private theorem seg_y (σ : Seg) {p : ℝ × ℝ} (hp : p ∈ segPoints σ)
    (h : (toPoint σ.1).2 = (toPoint σ.2).2) : p.2 = (toPoint σ.1).2 := by
  obtain ⟨t, -, -, -, hy⟩ := hp
  rw [hy, h, sub_self, mul_zero, add_zero]

private theorem seg_comm (a b : ℝ × ℝ) :
    SimpleGraph.Segment a b = SimpleGraph.Segment b a := by
  have key : ∀ a b : ℝ × ℝ, SimpleGraph.Segment a b ⊆ SimpleGraph.Segment b a := by
    rintro a b p ⟨t, h0, h1, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact Set.Subset.antisymm (key a b) (key b a)

/-- The segment from `(0, 0)` to `(1, 0)`; each coordinate `p - q` is the pair `(p, q)`. -/
private abbrev low : Seg := (((0, 0), (0, 0)), ((1, 0), (0, 0)))

/-- The segment from `(0, 1)` to `(1, 1)`. -/
private abbrev high : Seg := (((0, 0), (1, 0)), ((1, 0), (1, 0)))

/-- Two parallel segments, `low` and `high`, with bound `K = 2`. -/
private abbrev par : SegmentIntersectionCliqueInstance := ([low, high], 2)

/-- The diagonals from `(0, 0)` to `(2, 2)` and from `(0, 2)` to `(2, 0)`, with `K = 2`. -/
private abbrev cross : SegmentIntersectionCliqueInstance :=
  ([(((0, 0), (0, 0)), ((2, 0), (2, 0))), (((0, 0), (2, 0)), ((2, 0), (0, 0)))], 2)

/-- `low` and `high` lie on the lines `y = 0` and `y = 1`, so they are disjoint. -/
private theorem low_high : ¬ (segPoints low ∩ segPoints high).Nonempty := by
  rintro ⟨p, h0, h1⟩
  have e0 := seg_y _ h0 (by norm_num [toPoint, RayIntersectionClique.toInt])
  have e1 := seg_y _ h1 (by norm_num [toPoint, RayIntersectionClique.toInt])
  rw [e0] at e1
  norm_num [toPoint, RayIntersectionClique.toInt] at e1

private theorem par_wellFormed : SegmentIntersectionClique.WellFormed par := by
  refine ⟨by norm_num [toPoint, RayIntersectionClique.toInt], ?_, by decide, by decide⟩
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, or_false,
    List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
  intro h
  refine low_high ⟨(0, 0), ?_, ?_⟩
  · exact mem_seg _ 0 _ le_rfl zero_le_one (by norm_num [toPoint, RayIntersectionClique.toInt])
      (by norm_num [toPoint, RayIntersectionClique.toInt])
  · rw [← h]
    exact mem_seg _ 0 _ le_rfl zero_le_one (by norm_num [toPoint, RayIntersectionClique.toInt])
      (by norm_num [toPoint, RayIntersectionClique.toInt])

/-- The two parallel segments are an independent set of size `2`. -/
private theorem par_feasible : IndependentSetSegmentIntersectionFeasible par := by
  refine ⟨Finset.univ, by decide, fun u _ v _ huv hadj => ?_⟩
  simp only [SegmentIntersectionClique.Graph, SimpleGraph.fromRel_adj] at hadj
  fin_cases u <;> fin_cases v
  · exact huv rfl
  · rcases hadj.2 with h | h
    · exact low_high h
    · exact low_high (Set.inter_comm (segPoints high) _ ▸ h)
  · rcases hadj.2 with h | h
    · exact low_high (Set.inter_comm (segPoints high) _ ▸ h)
    · exact low_high h
  · exact huv rfl

/-- The decision problem accepts the two parallel segments with `K = 2`. -/
example : independentSetSegmentIntersectionDec (bitEncode par) = true := by
  simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, par_wellFormed, par_feasible]

/-- The diagonals cross at `(1, 1)`, so the well-formed instance has no independent set of size
`2`: rejected. -/
example : independentSetSegmentIntersectionDec (bitEncode cross) = false := by
  have hw : SegmentIntersectionClique.WellFormed cross := by
    refine ⟨by norm_num [toPoint, RayIntersectionClique.toInt], ?_, by decide, by decide⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, or_false,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro h
    have hp : ((0 : ℝ), (0 : ℝ)) ∈ segPoints (((0, 0), (0, 0)), ((2, 0), (2, 0))) :=
      mem_seg _ 0 _ le_rfl zero_le_one (by norm_num [toPoint, RayIntersectionClique.toInt])
        (by norm_num [toPoint, RayIntersectionClique.toInt])
    rw [h] at hp
    obtain ⟨t, -, -, hx, hy⟩ := hp
    norm_num [toPoint, RayIntersectionClique.toInt] at hx hy
    linarith
  have hadj : (Graph cross).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp only [SegmentIntersectionClique.Graph, SimpleGraph.fromRel_adj]
    refine ⟨by decide, Or.inl ⟨(1, 1), ?_, ?_⟩⟩ <;>
      exact mem_seg _ (1 / 2) _ (by norm_num) (by norm_num)
        (by norm_num [toPoint, RayIntersectionClique.toInt])
        (by norm_num [toPoint, RayIntersectionClique.toInt])
  have hf : ¬ IndependentSetSegmentIntersectionFeasible cross := by
    rintro ⟨S, hS, hind⟩
    have hc : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hS))
    exact hind (by simp [hc]) (by simp [hc]) hadj.ne hadj
  simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, hw, hf]

/-- A single segment with equal endpoints `(0, 0)` and `(0, 0)`, with `K = 1`. -/
private abbrev degen : SegmentIntersectionCliqueInstance :=
  ([(((0, 0), (0, 0)), ((0, 0), (0, 0)))], 1)

/-- `low` listed twice, the second time with its endpoints swapped, with `K = 1`. -/
private abbrev swapped : SegmentIntersectionCliqueInstance := ([low, (low.2, low.1)], 1)

/-- `low` and a second spelling of it, with `x`-coordinates `(1, 1)` and `(2, 1)`, i.e. `0` and
`1`, and `K = 1`. -/
private abbrev recoded : SegmentIntersectionCliqueInstance :=
  ([low, (((1, 1), (0, 0)), ((2, 1), (0, 0)))], 1)

/-- Decoding accepts a segment with equal endpoints: the encoded instance decodes back to
itself, and only `WellFormed`, after decoding, rejects it, although `{0}` is independent. -/
example : bitDecode (α := SegmentIntersectionCliqueInstance) (bitEncode degen) = some degen ∧
    IndependentSetSegmentIntersectionFeasible degen ∧
    independentSetSegmentIntersectionDec (bitEncode degen) = false := by
  have hw : ¬ SegmentIntersectionClique.WellFormed degen := fun h =>
    h.1 (((0, 0), (0, 0)), ((0, 0), (0, 0))) (by simp) rfl
  exact ⟨bitDecode_bitEncode _, ⟨{0}, by decide, by simp⟩,
    by simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, hw]⟩

/-- Decoding accepts the same segment listed twice with its endpoints swapped; the two entries are
one point set, so `WellFormed` rejects the instance although `{0}` is independent. -/
example : IndependentSetSegmentIntersectionFeasible swapped ∧
    independentSetSegmentIntersectionDec (bitEncode swapped) = false := by
  have hw : ¬ SegmentIntersectionClique.WellFormed swapped := by
    rintro ⟨-, h, -⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false] at h
    exact h.1 (seg_comm _ _)
  exact ⟨⟨{0}, by decide, by simp⟩,
    by simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, hw]⟩

/-- Coordinates are differences: `(1, 1)` and `(0, 0)` both encode `0`, so a second spelling of
`low` is the same point set and the instance is rejected. -/
example : independentSetSegmentIntersectionDec (bitEncode recoded) = false := by
  have hw : ¬ SegmentIntersectionClique.WellFormed recoded := by
    rintro ⟨-, h, -⟩
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false] at h
    apply h.1
    unfold segPoints
    congr 1
  simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, hw]

/-- `low` and `high` with `K = 0`. -/
private abbrev lowHighZero : SegmentIntersectionCliqueInstance := ([low, high], 0)

/-- `K = 0` is rejected after decoding, although the empty set is independent. -/
example : IndependentSetSegmentIntersectionFeasible ([low, high], 0) ∧
    independentSetSegmentIntersectionDec (bitEncode lowHighZero) = false := by
  have hw : ¬ SegmentIntersectionClique.WellFormed ([low, high], 0) :=
    fun h => absurd h.2.2.1 (by decide)
  exact ⟨⟨∅, le_rfl, by simp⟩,
    by simp [independentSetSegmentIntersectionDec, bitDecode_bitEncode, hw]⟩

/-- A bound above the number of segments is rejected after decoding. -/
example : ¬ SegmentIntersectionClique.WellFormed ([low, high], 3) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetSegmentIntersectionDec [true] = false := by
  have h : bitDecode (α := SegmentIntersectionCliqueInstance) [true] = none := rfl
  simp [independentSetSegmentIntersectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetSegmentIntersection
