/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoalitionalManipulationBordaDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.Karp.PartitionDouble
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.VetoManipulationHardnessMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CoalitionalManipulationVeto
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Borda coalitional weighted manipulation: membership in NP and NP-hardness

This module proves the two halves of the NP-completeness of CONSTRUCTIVE COALITIONAL WEIGHTED
MANIPULATION for the Borda rule with three candidates, the scoring rule with vector `(2, 1, 0)`:
`partitionDec_polyManyOneRed_coalitionalManipulationBorda`, a polynomial-time reduction from
PARTITION, and `coalitionalManipulationBorda_mem_NP`, membership in `Cslib.Complexity.NP`.

The reduction from PARTITION sends numbers `a₁, …, aₙ` with sum `s` to the instance with
preferred candidate `0`, manipulator weights `4a₁, …, 4aₙ`, and three nonmanipulator votes:
`([1, 2, 0], 2s)`, `([2, 1, 0], 2s)` and `([0, 2, 1], 1)`. Before manipulation, candidate `0` has
`2` points, candidate `1` has `6s` and candidate `2` has `6s + 1`. If the manipulators rank `0`
first, `0` gains `8s`, and `1` and `2` gain four times the total of the numbers whose manipulators
rank them second. So `0` wins exactly when each of these two totals is at most `s / 2`, that is,
when the numbers split into two halves of equal sum. A manipulator that does not rank `0` first
only lowers the margin of `0`; the proof counts points rather than moving `0` to the top.

The bit-level map composes the polynomial-time PARTITION-to-SUBSET-SUM machine
`reduceToSubsetSum`, which doubles the numbers and writes their sum first, the doubling pass
`DoubleStream.transform`, which doubles every number again, and a finite-state reframing pass
that writes the Borda instance, with the doubled sum as the weight of the first two votes.

Membership is proved by a reduction to veto manipulation, which is in NP
(`coalitionalManipulationVeto_mem_NP`). With three candidates, the Borda score of a candidate `c`
before manipulation is `2W - v_c`, where `W` is the total weight of the nonmanipulator votes and
`v_c` is the weight of the votes ranking `c` last in the list made of each nonmanipulator vote
twice and once more with its middle candidate ranked last. A manipulator of weight `w` that ranks
the preferred candidate `p` first raises the lead of `p` over each other candidate by `w` more
under Borda than under veto, so the veto instance adds, for each manipulator weight `w`, two votes
of weight `w`, one ranking each opponent of `p` last. On well-formed instances, `p` can then be
made the unique Borda winner exactly when it can be made the unique veto winner of the new
instance: both say that some sublist `s` of the manipulator weights `ws` satisfies
`B_lo < B_p + Σ ws + Σ s` and `B_hi < B_p + Σ ws + (Σ ws - Σ s)`, where `B_c` is the Borda score
before manipulation and `lo`, `hi` are the two other candidates. The bit-level map checks the
instance with `instanceValid`, reads `p` with a finite-state classifier, and writes the veto
instance with finite-state passes; malformed input goes to a fixed no-instance.

Source: V. Conitzer, T. Sandholm and J. Lang, "When are elections with few candidates hard to
manipulate?", Journal of the ACM 54(3) (2007), Article 14, Theorem 6 and Corollary 1, read in the
authors' posting https://www.lamsade.dauphine.fr/~lang/papers/csl08.pdf (the version read, p. 15).
They reduce PARTITION with numbers `k₁, …, kₙ` of sum `2K` to the instance with manipulator weights
`(α₁ + α₂) kᵢ` and two nonmanipulator votes of weight `(2α₁ - α₂) K - 1` ranking `(a, b, p)` and
`(b, a, p)`, for a scoring vector `(α₁, α₂, 0)` with `α₂ ≥ 2`. The instance here, with the vector
`(2, 1, 0)` itself, is derived here: its weights are produced by the existing doubling passes,
without a subtraction. Membership in NP is stated there as part of the same results, with the
remark that it is easy; the reduction to veto manipulation is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.Partition
open Cslib.Complexity.Karp.VetoManipulation
  (dbl delimit_eq dbl_append dbl_dbl vetoHead bitEncode_triple bitEncode_listNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Scores -/

-- The six rankings of the three candidates.
private theorem isRanking_cases {v : List ℕ} (hv : IsRanking v) :
    v = [0, 1, 2] ∨ v = [0, 2, 1] ∨ v = [1, 0, 2] ∨ v = [1, 2, 0] ∨ v = [2, 0, 1] ∨
      v = [2, 1, 0] := by
  unfold IsRanking at hv
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, v = [a, b, d] := by
    match v, hv.length_eq with
    | [a, b, d], _ => exact ⟨a, b, d, rfl⟩
  have ha : a < 3 := by
    have := hv.mem_iff.mp (by simp : a ∈ [a, b, d]); simp at this; omega
  have hb : b < 3 := by
    have := hv.mem_iff.mp (by simp : b ∈ [a, b, d]); simp at this; omega
  have hd : d < 3 := by
    have := hv.mem_iff.mp (by simp : d ∈ [a, b, d]); simp at this; omega
  revert hv
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide

-- The Borda points of the three candidates on a ranking.
private theorem points_cases {v : List ℕ} (hv : IsRanking v) :
    (points bordaVector v 0 = 2 ∧ points bordaVector v 1 = 1 ∧ points bordaVector v 2 = 0) ∨
    (points bordaVector v 0 = 2 ∧ points bordaVector v 1 = 0 ∧ points bordaVector v 2 = 1) ∨
    (points bordaVector v 0 = 1 ∧ points bordaVector v 1 = 2 ∧ points bordaVector v 2 = 0) ∨
    (points bordaVector v 0 = 1 ∧ points bordaVector v 1 = 0 ∧ points bordaVector v 2 = 2) ∨
    (points bordaVector v 0 = 0 ∧ points bordaVector v 1 = 2 ∧ points bordaVector v 2 = 1) ∨
    (points bordaVector v 0 = 0 ∧ points bordaVector v 1 = 1 ∧ points bordaVector v 2 = 2) := by
  rcases isRanking_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem score_cons (α : List ℕ) (v : List ℕ × ℕ) (vs : List (List ℕ × ℕ)) (c : ℕ) :
    score α (v :: vs) c = v.2 * points α v.1 c + score α vs c := by
  simp [score]

private theorem score_append (α : List ℕ) (vs ws : List (List ℕ × ℕ)) (c : ℕ) :
    score α (vs ++ ws) c = score α vs c + score α ws c := by
  simp [score]

-- Weights scaled by `4` scale every score by `4`.
private theorem score_zip_map_four (α : List ℕ) :
    ∀ (T : List (List ℕ)) (as : List ℕ) (c : ℕ),
      score α (T.zip (as.map (4 * ·))) c = 4 * score α (T.zip as) c
  | [], _, _ => by simp [score]
  | _ :: _, [], _ => by simp [score]
  | v :: T, a :: as, c => by
    rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons, score_cons, score_cons,
      score_zip_map_four α T as c]
    ring

-- For linear votes `T` with weights `as`: the three Borda scores add up to three times the total
-- weight, candidate `0` scores at most twice the total weight, and the weights of the votes giving
-- candidate `1` some points form a sublist `l` with `Σ l ≤ score 1` and
-- `score 0 + score 1 ≤ Σ l + 2 Σ as`.
private theorem split_scores :
    ∀ (T : List (List ℕ)) (as : List ℕ), T.length = as.length → (∀ v ∈ T, IsRanking v) →
      ∃ l : List ℕ, l.Sublist as ∧
        score bordaVector (T.zip as) 0 + score bordaVector (T.zip as) 1 +
          score bordaVector (T.zip as) 2 = 3 * as.sum ∧
        score bordaVector (T.zip as) 0 ≤ 2 * as.sum ∧
        l.sum ≤ score bordaVector (T.zip as) 1 ∧
        score bordaVector (T.zip as) 0 + score bordaVector (T.zip as) 1 ≤ l.sum + 2 * as.sum
  | [], [], _, _ => ⟨[], List.Sublist.slnil, by simp [score]⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: T, a :: as, h, hT => by
    obtain ⟨l, hl, h1, h2, h3, h4⟩ := split_scores T as (by simpa using h)
      fun u hu => hT u (List.mem_cons_of_mem _ hu)
    simp only [List.zip_cons_cons, score_cons, List.sum_cons]
    rcases points_cases (hT v (List.mem_cons_self ..)) with
      ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      rw [e0, e1, e2]
    · exact ⟨a :: l, hl.cons_cons a, by simp only [List.sum_cons]; omega⟩
    · exact ⟨l, hl.cons a, by omega⟩
    · exact ⟨a :: l, hl.cons_cons a, by simp only [List.sum_cons]; omega⟩
    · exact ⟨l, hl.cons a, by omega⟩
    · exact ⟨a :: l, hl.cons_cons a, by simp only [List.sum_cons]; omega⟩
    · exact ⟨a :: l, hl.cons_cons a, by simp only [List.sum_cons]; omega⟩

-- Every sublist `l` of the weights `as` is realized by votes ranking `0` first: `[0, 1, 2]` for
-- the weights in `l`, `[0, 2, 1]` for the others.
private theorem realize {l as : List ℕ} (h : l.Sublist as) :
    ∃ T : List (List ℕ), T.length = as.length ∧ (∀ v ∈ T, IsRanking v) ∧
      score bordaVector (T.zip as) 0 = 2 * as.sum ∧ score bordaVector (T.zip as) 1 = l.sum ∧
      score bordaVector (T.zip as) 1 + score bordaVector (T.zip as) 2 = as.sum := by
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp [score]⟩
  | @cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, h0, h1, h2⟩ := ih
    refine ⟨[0, 2, 1] :: T, by simp [hl], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · change List.Perm [0, 2, 1] [0, 1, 2]
        decide
      · exact hT v hv
    · simp only [List.zip_cons_cons, score_cons, List.sum_cons]
      have e0 : points bordaVector [0, 2, 1] 0 = 2 := by decide
      have e1 : points bordaVector [0, 2, 1] 1 = 0 := by decide
      have e2 : points bordaVector [0, 2, 1] 2 = 1 := by decide
      rw [e0, e1, e2]
      omega
  | @cons_cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, h0, h1, h2⟩ := ih
    refine ⟨[0, 1, 2] :: T, by simp [hl], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · change List.Perm [0, 1, 2] [0, 1, 2]
        decide
      · exact hT v hv
    · simp only [List.zip_cons_cons, score_cons, List.sum_cons]
      have e0 : points bordaVector [0, 1, 2] 0 = 2 := by decide
      have e1 : points bordaVector [0, 1, 2] 1 = 1 := by decide
      have e2 : points bordaVector [0, 1, 2] 2 = 0 := by decide
      rw [e0, e1, e2]
      omega

/-! ### The election of the reduction -/

-- The nonmanipulator scores: `2` for candidate `0`, `3t` for `1` and `3t + 1` for `2`.
private theorem score_votes (t : ℕ) :
    score bordaVector [([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)] 0 = 2 ∧
      score bordaVector [([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)] 1 = 3 * t ∧
      score bordaVector [([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)] 2 = 3 * t + 1 := by
  have p0 : points bordaVector [1, 2, 0] 0 = 0 := by decide
  have p1 : points bordaVector [1, 2, 0] 1 = 2 := by decide
  have p2 : points bordaVector [1, 2, 0] 2 = 1 := by decide
  have q0 : points bordaVector [2, 1, 0] 0 = 0 := by decide
  have q1 : points bordaVector [2, 1, 0] 1 = 1 := by decide
  have q2 : points bordaVector [2, 1, 0] 2 = 2 := by decide
  have r0 : points bordaVector [0, 2, 1] 0 = 2 := by decide
  have r1 : points bordaVector [0, 2, 1] 1 = 0 := by decide
  have r2 : points bordaVector [0, 2, 1] 2 = 1 := by decide
  simp only [score_cons, p0, p1, p2, q0, q1, q2, r0, r1, r2]
  simp only [score, List.map_nil, List.sum_nil]
  omega

private theorem wellFormed_reduction (as : List ℕ) :
    WellFormed ([([1, 2, 0], 2 * as.sum), ([2, 1, 0], 2 * as.sum), ([0, 2, 1], 1)],
      as.map (4 * ·), 0) := by
  refine ⟨?_, by norm_num⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl) <;> simp only [IsRanking] <;> decide

-- The manipulators can make `0` the unique Borda winner exactly when the numbers have a partition.
private theorem feasible_reduction_iff (as : List ℕ) :
    CoalitionalManipulationBordaFeasible
        ([([1, 2, 0], 2 * as.sum), ([2, 1, 0], 2 * as.sum), ([0, 2, 1], 1)], as.map (4 * ·), 0) ↔
      PartitionFeasible as := by
  obtain ⟨s0, s1, s2⟩ := score_votes (2 * as.sum)
  constructor
  · rintro ⟨T, hl, hT, hw⟩
    have hl' : T.length = as.length := by simpa using hl
    obtain ⟨l, hsub, h1, h2, h3, h4⟩ := split_scores T as hl' hT
    have hw1 := hw 1 (by norm_num) (by norm_num)
    have hw2 := hw 2 (by norm_num) (by norm_num)
    simp only [score_append, score_zip_map_four, s0, s1, s2] at hw1 hw2
    exact ⟨l, hsub, by omega⟩
  · rintro ⟨l, hsub, hl⟩
    obtain ⟨T, hlen, hT, h0, h1, h2⟩ := realize hsub
    refine ⟨T, by simpa using hlen, hT, fun c hc hc0 => ?_⟩
    simp only [score_append, score_zip_map_four, s0]
    interval_cases c
    · exact absurd rfl hc0
    · rw [s1]
      omega
    · rw [s2]
      omega

-- The image of an undecodable bit string is a no-instance: with no manipulators, candidate `1`
-- has `6` points and candidate `0` has `2`.
private theorem not_feasible_noInstance :
    ¬ (WellFormed (([([1, 2, 0], 2), ([2, 1, 0], 2), ([0, 2, 1], 1)], [], 0) :
        CoalitionalManipulationInstance) ∧
      CoalitionalManipulationBordaFeasible
        (([([1, 2, 0], 2), ([2, 1, 0], 2), ([0, 2, 1], 1)], [], 0) :
          CoalitionalManipulationInstance)) := by
  rintro ⟨-, T, hT, -, h⟩
  rw [List.length_eq_zero_iff.mp hT] at h
  exact absurd (h 1 (by decide) (by decide)) (by decide)

/-! ### The bit-level map -/

-- The fixed bits between the two copies of the weight: the end of the first vote and the second
-- vote's ranking.
private def bordaMid : List Bool :=
  [true, false] ++
    (delimit (bitEncode ([2, 1, 0] : List ℕ))).flatMap fun c => [true, true, true, c]

-- The fixed bits after the second copy of the weight: the end of the second vote, the third vote
-- and the end of the vote list.
private def bordaTail : List Bool :=
  [true, false] ++
    (delimit (bitEncode (([0, 2, 1], 1) : List ℕ × ℕ))).flatMap (fun c => [true, c]) ++ [false]

-- Write every bit `c` as `true, true, true, c`.
private def quad : List Bool → List Bool :=
  scan (fun (_ : Unit) c => ((), [true, true, true, c])) (fun _ => []) ()

private theorem quad_eq (l : List Bool) : quad l = l.flatMap fun c => [true, true, true, c] := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [quad, scan] using ih

-- Read a bit string whose first frame holds a target and whose suffix holds numbers, and write
-- the Borda instance with that target as the weight of the first two votes and those numbers as
-- manipulator weights.
private def bordaFrame (y : List Bool) : List Bool :=
  vetoHead ++ (quad (field true false y) ++ (bordaMid ++ (quad (field true false y) ++
    (bordaTail ++ delimit (field false true y)))))

-- The map of the reduction: PARTITION to SUBSET-SUM, doubling, and reframing.
private def bordaMap : List Bool → List Bool :=
  bordaFrame ∘ DoubleStream.transform .start ∘ reduceToSubsetSum

private theorem isPolyTime_bordaFrame : ComplexityTheory.IsPolyTime bordaFrame :=
  polyAppend (polyConst vetoHead)
    (polyAppend ((polyField true false).comp (polyScan _ _ _))
      (polyAppend (polyConst bordaMid)
        (polyAppend ((polyField true false).comp (polyScan _ _ _))
          (polyAppend (polyConst bordaTail) ((polyField false true).comp polyDelimit)))))

private theorem isPolyTime_bordaMap : ComplexityTheory.IsPolyTime bordaMap :=
  (MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    DoubleStream.isPolyTime_transform).comp isPolyTime_bordaFrame

-- The doubling pass doubles the target and every number of a SUBSET-SUM encoding.
private theorem transform_encodeSS (ds : List ℕ) (t : ℕ) :
    DoubleStream.transform .start (Cslib.Complexity.Karp.encodeSS ds t) =
      Cslib.Complexity.Karp.encodeSS (ds.map (· * 2)) (t * 2) := by
  have h := DoubleStream.transform_nums (t :: ds)
  simpa [Cslib.Complexity.Karp.encodeSS, List.flatMap_cons] using h

private theorem bitEncode_votes (t : ℕ) :
    bitEncode ([([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)] : List (List ℕ × ℕ)) =
      delimit (delimit (bitEncode ([1, 2, 0] : List ℕ)) ++ encodeNat t) ++
        (delimit (delimit (bitEncode ([2, 1, 0] : List ℕ)) ++ encodeNat t) ++
          delimit (bitEncode (([0, 2, 1], 1) : List ℕ × ℕ))) := by
  change ((([([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)] : List (List ℕ × ℕ)).map
    bitEncode).map delimit).flatten = _
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

-- On a SUBSET-SUM encoding with numbers `ds` and target `t`, the reframing pass writes the Borda
-- instance with votes `([1, 2, 0], t)`, `([2, 1, 0], t)`, `([0, 2, 1], 1)`, manipulator weights
-- `ds` and preferred candidate `0`.
private theorem bordaFrame_encodeSS (ds : List ℕ) (t : ℕ) :
    bordaFrame (Cslib.Complexity.Karp.encodeSS ds t) =
      bitEncode (([([1, 2, 0], t), ([2, 1, 0], t), ([0, 2, 1], 1)], ds, 0) :
        CoalitionalManipulationInstance) := by
  rw [bordaFrame, Cslib.Complexity.Karp.encodeSS, field_delimit, field_delimit,
    bitEncode_triple, bitEncode_votes, bitEncode_listNat ds]
  simp only [ite_true, quad_eq, vetoHead, bordaMid, bordaTail, ← dbl_dbl]
  simp only [delimit_eq, dbl_append, List.append_assoc]
  rfl

private theorem bordaMap_of_bitDecode_some {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    bordaMap x = bitEncode (([([1, 2, 0], 2 * as.sum), ([2, 1, 0], 2 * as.sum),
      ([0, 2, 1], 1)], as.map (4 * ·), 0) : CoalitionalManipulationInstance) := by
  rw [bordaMap, Function.comp_apply, Function.comp_apply, reduceToSubsetSum, h,
    transform_encodeSS, bordaFrame_encodeSS]
  have hm : (as.map (· * 2)).map (· * 2) = as.map (4 * ·) := by
    rw [List.map_map]
    exact List.map_congr_left fun n _ => by simp only [Function.comp_apply]; omega
  rw [hm, Nat.mul_comm as.sum 2]

private theorem bordaMap_of_bitDecode_none {x : List Bool}
    (h : bitDecode (α := List ℕ) x = none) :
    bordaMap x = bitEncode (([([1, 2, 0], 2), ([2, 1, 0], 2), ([0, 2, 1], 1)], [], 0) :
      CoalitionalManipulationInstance) := by
  rw [bordaMap, Function.comp_apply, Function.comp_apply, reduceToSubsetSum, h,
    Cslib.Complexity.Karp.noSS, transform_encodeSS, bordaFrame_encodeSS]
  rfl

/-! ### The reduction -/

/-- **PARTITION reduces to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three
candidates.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Conitzer, Sandholm and Lang (2007), Corollary 1. -/
public theorem partitionDec_polyManyOneRed_coalitionalManipulationBorda :
    Cslib.Complexity.PolyManyOneRed
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec
      coalitionalManipulationBordaDec := by
  classical
  refine ⟨bordaMap, isPolyTime_bordaMap, fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    rw [bordaMap_of_bitDecode_none h]
    delta coalitionalManipulationBordaDec
    simp only [partitionDec, h, bitDecode_bitEncode]
    exact (decide_eq_false not_feasible_noInstance).symm
  | some as =>
    rw [bordaMap_of_bitDecode_some h]
    delta coalitionalManipulationBordaDec
    simp only [partitionDec, h, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right
      (wellFormed_reduction as)]
    exact (feasible_reduction_iff as).symm

/-! ### Membership: Borda manipulation as veto manipulation -/

section Membership

open Cslib.GameTheory.VetoPartition
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationVeto

-- The Borda points of `p`, `lowOpponent p` and `highOpponent p` on a ranking.
private theorem points_cases_gen {v : List ℕ} (hv : IsRanking v) {p : ℕ} (hp : p < 3) :
    (points bordaVector v p = 2 ∧ points bordaVector v (lowOpponent p) = 1 ∧
        points bordaVector v (highOpponent p) = 0) ∨
      (points bordaVector v p = 2 ∧ points bordaVector v (lowOpponent p) = 0 ∧
        points bordaVector v (highOpponent p) = 1) ∨
      (points bordaVector v p = 1 ∧ points bordaVector v (lowOpponent p) = 2 ∧
        points bordaVector v (highOpponent p) = 0) ∨
      (points bordaVector v p = 1 ∧ points bordaVector v (lowOpponent p) = 0 ∧
        points bordaVector v (highOpponent p) = 2) ∨
      (points bordaVector v p = 0 ∧ points bordaVector v (lowOpponent p) = 2 ∧
        points bordaVector v (highOpponent p) = 1) ∨
      (points bordaVector v p = 0 ∧ points bordaVector v (lowOpponent p) = 1 ∧
        points bordaVector v (highOpponent p) = 2) := by
  rcases isRanking_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases p <;> decide

-- For linear votes `T` with weights `ws` and a candidate `p < 3`, with `P`, `A`, `H` the scores of
-- `p`, `lowOpponent p`, `highOpponent p`: `P + A + H = 3 Σ ws`, `P ≤ 2 Σ ws`, and the weights of
-- the votes giving `highOpponent p` some points form a sublist `l` with `Σ l ≤ H` and
-- `P + H ≤ Σ l + 2 Σ ws`.
private theorem split_scores_gen {p : ℕ} (hp : p < 3) :
    ∀ (T : List (List ℕ)) (ws : List ℕ), T.length = ws.length → (∀ v ∈ T, IsRanking v) →
      ∃ l : List ℕ, l.Sublist ws ∧
        score bordaVector (T.zip ws) p + score bordaVector (T.zip ws) (lowOpponent p) +
          score bordaVector (T.zip ws) (highOpponent p) = 3 * ws.sum ∧
        score bordaVector (T.zip ws) p ≤ 2 * ws.sum ∧
        l.sum ≤ score bordaVector (T.zip ws) (highOpponent p) ∧
        score bordaVector (T.zip ws) p + score bordaVector (T.zip ws) (highOpponent p) ≤
          l.sum + 2 * ws.sum
  | [], [], _, _ => ⟨[], List.Sublist.slnil, by simp [score]⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: T, w :: ws, h, hT => by
    obtain ⟨l, hl, h1, h2, h3, h4⟩ := split_scores_gen hp T ws (by simpa using h)
      fun u hu => hT u (List.mem_cons_of_mem _ hu)
    simp only [List.zip_cons_cons, score_cons, List.sum_cons]
    rcases points_cases_gen (hT v (List.mem_cons_self ..)) hp with
      ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
      rw [e0, e1, e2]
    · exact ⟨l, hl.cons w, by omega⟩
    · exact ⟨w :: l, hl.cons_cons w, by simp only [List.sum_cons]; omega⟩
    · exact ⟨l, hl.cons w, by omega⟩
    · exact ⟨w :: l, hl.cons_cons w, by simp only [List.sum_cons]; omega⟩
    · exact ⟨w :: l, hl.cons_cons w, by simp only [List.sum_cons]; omega⟩
    · exact ⟨w :: l, hl.cons_cons w, by simp only [List.sum_cons]; omega⟩

-- For `p < 3`, the two rankings with `p` first, and their points.
private theorem first_rankings {p : ℕ} (hp : p < 3) :
    IsRanking [p, highOpponent p, lowOpponent p] ∧ IsRanking [p, lowOpponent p, highOpponent p] ∧
      points bordaVector [p, highOpponent p, lowOpponent p] p = 2 ∧
      points bordaVector [p, highOpponent p, lowOpponent p] (lowOpponent p) = 0 ∧
      points bordaVector [p, highOpponent p, lowOpponent p] (highOpponent p) = 1 ∧
      points bordaVector [p, lowOpponent p, highOpponent p] p = 2 ∧
      points bordaVector [p, lowOpponent p, highOpponent p] (lowOpponent p) = 1 ∧
      points bordaVector [p, lowOpponent p, highOpponent p] (highOpponent p) = 0 := by
  simp only [IsRanking]
  interval_cases p <;> decide

-- Every sublist `s` of the weights `ws` is realized by votes ranking `p` first: the weights in `s`
-- rank `highOpponent p` second, the others `lowOpponent p`.
private theorem realize_gen {p : ℕ} (hp : p < 3) {s ws : List ℕ} (h : s.Sublist ws) :
    ∃ T : List (List ℕ), T.length = ws.length ∧ (∀ v ∈ T, IsRanking v) ∧
      score bordaVector (T.zip ws) p = 2 * ws.sum ∧
      score bordaVector (T.zip ws) (highOpponent p) = s.sum ∧
      score bordaVector (T.zip ws) (lowOpponent p) + s.sum = ws.sum := by
  obtain ⟨r1, r2, a0, a1, a2, b0, b1, b2⟩ := first_rankings hp
  induction h with
  | slnil => exact ⟨[], rfl, by simp, by simp [score]⟩
  | @cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, h0, h1, h2⟩ := ih
    refine ⟨[p, lowOpponent p, highOpponent p] :: T, by simp [hl], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r2
      · exact hT v hv
    · simp only [List.zip_cons_cons, score_cons, List.sum_cons]
      rw [b0, b1, b2]
      omega
  | @cons_cons l₁ l₂ x _ ih =>
    obtain ⟨T, hl, hT, h0, h1, h2⟩ := ih
    refine ⟨[p, highOpponent p, lowOpponent p] :: T, by simp [hl], ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r1
      · exact hT v hv
    · simp only [List.zip_cons_cons, score_cons, List.sum_cons]
      rw [a0, a1, a2]
      omega

-- Borda manipulation as a sublist criterion: the weights in `s` rank `highOpponent p` second.
private theorem bordaFeasible_iff_split (S : List (List ℕ × ℕ)) (ws : List ℕ) {p : ℕ}
    (hp : p < 3) :
    CoalitionalManipulationBordaFeasible (S, ws, p) ↔
      ∃ s : List ℕ, s.Sublist ws ∧
        score bordaVector S (lowOpponent p) < score bordaVector S p + ws.sum + s.sum ∧
        score bordaVector S (highOpponent p) <
          score bordaVector S p + ws.sum + (ws.sum - s.sum) := by
  obtain ⟨hlo, hhi, hlp, hhp, -, hcover⟩ := opponents hp
  constructor
  · rintro ⟨T, hl, hT, hw⟩
    obtain ⟨l, hsub, h1, h2, h3, h4⟩ := split_scores_gen hp T ws hl hT
    have hwl := hw _ hlo hlp
    have hwh := hw _ hhi hhp
    simp only [score_append] at hwl hwh
    have hle : l.sum ≤ ws.sum := hsub.sum_le_sum fun _ _ => Nat.zero_le _
    exact ⟨l, hsub, by omega, by omega⟩
  · rintro ⟨s, hsub, h1, h2⟩
    obtain ⟨T, hl, hT, h0, hh, ha⟩ := realize_gen hp hsub
    have hle : s.sum ≤ ws.sum := hsub.sum_le_sum fun _ _ => Nat.zero_le _
    refine ⟨T, hl, hT, fun c hc hcp => ?_⟩
    simp only [score_append]
    rcases hcover c hc with rfl | rfl | rfl
    · exact absurd rfl hcp
    · omega
    · omega

-- The middle candidate of a ranking is a candidate.
private theorem mid_lt {v : List ℕ} (hv : IsRanking v) : v.getD 1 0 < 3 := by
  rcases isRanking_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- The votes of the veto instance: those of `S` twice, each vote of `S` once more with its middle
-- candidate ranked last, and votes of the manipulators' weights ranking each opponent of `p`
-- last.
private def vetoVotes (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ) : List (List ℕ × ℕ) :=
  S ++ S ++ S.map (fun v => (vetoBallot (v.1.getD 1 0), v.2)) ++
    ws.map (fun w => (vetoBallot (lowOpponent p), w)) ++
    ws.map (fun w => (vetoBallot (highOpponent p), w))

-- On one vote of weight `w`: twice its veto count, the veto count of its copy with the middle
-- candidate last, and its Borda points add up to `2 w`.
private theorem vote_coef {v : List ℕ} (hv : IsRanking v) {c : ℕ} (hc : c < 3) (w : ℕ) :
    2 * (if v.getLast? = some c then w else 0) +
        (if (vetoBallot (v.getD 1 0)).getLast? = some c then w else 0) +
      w * points bordaVector v c = 2 * w := by
  have key : 2 * (if v.getLast? = some c then 1 else 0) +
      (if (vetoBallot (v.getD 1 0)).getLast? = some c then 1 else 0) +
        points bordaVector v c = 2 := by
    rcases isRanking_cases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases c <;>
      decide
  have e1 : (if v.getLast? = some c then w else 0) =
      w * (if v.getLast? = some c then 1 else 0) := by
    split_ifs <;> simp
  have e2 : (if (vetoBallot (v.getD 1 0)).getLast? = some c then w else 0) =
      w * (if (vetoBallot (v.getD 1 0)).getLast? = some c then 1 else 0) := by
    split_ifs <;> simp
  rw [e1, e2]
  calc _ = w * (2 * (if v.getLast? = some c then 1 else 0) +
        (if (vetoBallot (v.getD 1 0)).getLast? = some c then 1 else 0) +
          points bordaVector v c) := by ring
    _ = 2 * w := by rw [key]; ring

-- Borda scores as veto counts.
private theorem vetoCount_add_score (S : List (List ℕ × ℕ)) (hS : ∀ v ∈ S, IsRanking v.1)
    {c : ℕ} (hc : c < 3) :
    2 * vetoCount S c + vetoCount (S.map fun v => (vetoBallot (v.1.getD 1 0), v.2)) c +
      score bordaVector S c = 2 * (S.map Prod.snd).sum := by
  induction S with
  | nil => simp [vetoCount, score]
  | cons v S ih =>
    have ih' := ih fun u hu => hS u (List.mem_cons_of_mem _ hu)
    have hv := vote_coef (hS v (List.mem_cons_self ..)) hc v.2
    simp only [List.map_cons, vetoCount_cons, score_cons, List.sum_cons]
    omega

private theorem vetoCount_map_ballot (ws : List ℕ) (d c : ℕ) :
    vetoCount (ws.map fun w => (vetoBallot d, w)) c = if d = c then ws.sum else 0 := by
  induction ws with
  | nil => simp [vetoCount]
  | cons w ws ih =>
    simp only [List.map_cons, vetoCount_cons, getLast?_vetoBallot, Option.some.injEq, ih,
      List.sum_cons]
    split_ifs <;> omega

private theorem vetoVotes_wellFormed (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ)
    (h : WellFormed (S, ws, p)) : WellFormed (vetoVotes S ws p, ws, p) := by
  obtain ⟨hS, hp⟩ := h
  obtain ⟨hlo, hhi, -⟩ := opponents hp
  refine ⟨fun b hb => ?_, hp⟩
  simp only [vetoVotes, List.mem_append, List.mem_map] at hb
  rcases hb with (((hb | hb) | ⟨v, hv, rfl⟩) | ⟨w, -, rfl⟩) | ⟨w, -, rfl⟩
  · exact hS b hb
  · exact hS b hb
  · exact vetoBallot_perm (mid_lt (hS v hv))
  · exact vetoBallot_perm hlo
  · exact vetoBallot_perm hhi

-- On well-formed instances, Borda manipulation is veto manipulation on `vetoVotes`.
private theorem bordaFeasible_iff_vetoFeasible (S : List (List ℕ × ℕ)) (ws : List ℕ) (p : ℕ)
    (h : WellFormed (S, ws, p)) :
    CoalitionalManipulationBordaFeasible (S, ws, p) ↔
      CoalitionalManipulationVetoFeasible (vetoVotes S ws p, ws, p) := by
  have hS : ∀ v ∈ S, IsRanking v.1 := h.1
  have hp : p < 3 := h.2
  obtain ⟨hlo, hhi, hlp, hhp, hlh, -⟩ := opponents hp
  rw [bordaFeasible_iff_split S ws hp,
    coalitionalManipulationVetoFeasible_iff_sublist _ ws p (vetoVotes_wellFormed S ws p h)]
  have ep := vetoCount_add_score S hS hp
  have el := vetoCount_add_score S hS hlo
  have eh := vetoCount_add_score S hS hhi
  have hvp : vetoCount (vetoVotes S ws p) p + score bordaVector S p =
      2 * (S.map Prod.snd).sum := by
    simp only [vetoVotes, vetoCount_append, vetoCount_map_ballot, hlp, hhp, ↓reduceIte]
    omega
  have hvl : vetoCount (vetoVotes S ws p) (lowOpponent p) + score bordaVector S (lowOpponent p) =
      2 * (S.map Prod.snd).sum + ws.sum := by
    simp only [vetoVotes, vetoCount_append, vetoCount_map_ballot, Ne.symm hlh, ↓reduceIte]
    omega
  have hvh : vetoCount (vetoVotes S ws p) (highOpponent p) +
      score bordaVector S (highOpponent p) = 2 * (S.map Prod.snd).sum + ws.sum := by
    simp only [vetoVotes, vetoCount_append, vetoCount_map_ballot, hlh, ↓reduceIte]
    omega
  refine exists_congr fun s => and_congr_right fun hs => ?_
  have hle : s.sum ≤ ws.sum := hs.sum_le_sum fun _ _ => Nat.zero_le _
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

end Membership

/-! ### Membership: the bit-level map to veto instances -/

section MembershipMap

open Cslib.GameTheory.VetoPartition
open Cslib.Complexity.Karp.ManipulationInstance
open Cslib.Complexity.Karp.VetoManipulation
  (polyIte frameList decode_frameList decode_prod_delimit raw_of_bitDecode vote_raw)
open Cslib.Complexity.PolynomialEncoding (mapM_decode_nat)

-- Reading the entries of a ranking: the index of the current entry (stopping at `3`), whether a
-- payload bit is due, and the classifier state of the middle entry.
private abbrev RkSt := Fin 4 × Bool × Fin 5

-- One step of the entry reader on a bit of the ranking.
private def rkStep : RkSt → Bool → RkSt
  | (i, false, c), true => (i, true, c)
  | (i, false, c), false => (if i = 3 then 3 else i + 1, false, c)
  | (i, true, c), b => (i, false, if i = 1 then leafStep c b else c)

private theorem rkStep_entry (e r : List Bool) (i : Fin 4) (c : Fin 5) :
    (delimit e ++ r).foldl rkStep (i, false, c) =
      r.foldl rkStep (if i = 3 then 3 else i + 1, false,
        if i = 1 then e.foldl leafStep c else c) := by
  induction e generalizing c with
  | nil => by_cases hi : i = 1 <;> simp [delimit, rkStep, hi]
  | cons b e ih =>
    simp only [delimit, List.cons_append, List.foldl_cons, rkStep]
    rw [ih]
    by_cases hi : i = 1 <;> simp [hi]

private theorem rkStep_three (e₀ e₁ e₂ : List Bool) :
    (([e₀, e₁, e₂].map delimit).flatten).foldl rkStep (0, false, 0) =
      (3, false, e₁.foldl leafStep 0) := by
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
  rw [rkStep_entry, rkStep_entry, rkStep_entry, List.foldl_nil]
  simp

-- Reading the payload of a vote: inside the ranking frame (with the entry reader and whether a
-- ranking bit is due), or in the weight.
private abbrev MidSt := Option (RkSt × Bool)

-- The bits written for the ballot of a vote whose middle entry left the classifier in state `c`:
-- the ballot ranking `leafRes c` last, inside the frames of the vote list and of the vote.
private def ballotHead (c : Fin 5) : List Bool :=
  dbl (delimit (bitEncode (vetoBallot (leafRes c))))

-- One step of the vote reader: at the end of the ranking frame it writes the ballot, and it
-- writes each bit `b` of the weight as `true, b`.
private def midStep : MidSt → Bool → MidSt × List Bool
  | some (r, false), true => (some (r, true), [])
  | some (r, false), false => (none, ballotHead r.2.2)
  | some (r, true), b => (some (rkStep r b, false), [])
  | none, b => (none, [true, b])

private def midStart : MidSt := some ((0, false, 0), false)

-- The vote reader on a list of bits: its final state and what it writes.
private def midRun : MidSt → List Bool → MidSt × List Bool
  | m, [] => (m, [])
  | m, b :: l =>
    ((midRun (midStep m b).1 l).1, (midStep m b).2 ++ (midRun (midStep m b).1 l).2)

private theorem midRun_rank (rk l : List Bool) (r : RkSt) :
    midRun (some (r, false)) (dbl rk ++ l) = midRun (some (rk.foldl rkStep r, false)) l := by
  induction rk generalizing r with
  | nil => rfl
  | cons d rk ih =>
    rw [show dbl (d :: rk) = true :: d :: dbl rk from rfl, List.foldl_cons, ← ih]
    simp [midRun, midStep]

private theorem midRun_none (wt : List Bool) : midRun none wt = (none, dbl wt) := by
  induction wt with
  | nil => rfl
  | cons b wt ih =>
    rw [show dbl (b :: wt) = true :: b :: dbl wt from rfl]
    simp [midRun, midStep, ih]

private theorem midRun_vote (rk wt : List Bool) :
    midRun midStart (delimit rk ++ wt) =
      (none, ballotHead (rk.foldl rkStep (0, false, 0)).2.2 ++ dbl wt) := by
  rw [delimit_eq, List.append_assoc, midStart, midRun_rank]
  simp [midRun, midStep, midRun_none]

-- The pass over the vote list: each vote with its middle candidate ranked last.
private abbrev OutSt := MidSt × Bool

-- One step of the pass: it hands each payload bit of a vote frame to the vote reader, and closes
-- the frame it writes when the vote's frame ends.
private def outStep : OutSt → Bool → OutSt × List Bool
  | (m, false), true => ((m, true), [])
  | (_, false), false => ((midStart, false), [false])
  | (m, true), b => (((midStep m b).1, false), (midStep m b).2)

private def midVotes : List Bool → List Bool := scan outStep (fun _ => []) (midStart, false)

private theorem out_dbl (v rest : List Bool) (m : MidSt) :
    scan outStep (fun _ => []) (m, false) (dbl v ++ rest) =
      (midRun m v).2 ++ scan outStep (fun _ => []) ((midRun m v).1, false) rest := by
  induction v generalizing m with
  | nil => rfl
  | cons b v ih =>
    rw [show dbl (b :: v) = true :: b :: dbl v from rfl]
    simp only [List.cons_append, scan, outStep, midRun, List.nil_append, ih, List.append_assoc]

private theorem midVotes_vote (e₀ e₁ e₂ wt rest : List Bool) :
    midVotes (delimit (delimit (([e₀, e₁, e₂].map delimit).flatten) ++ wt) ++ rest) =
      delimit (delimit (bitEncode (vetoBallot (leafRes (e₁.foldl leafStep 0)))) ++ wt) ++
        midVotes rest := by
  rw [midVotes, delimit_eq (delimit _ ++ wt), List.append_assoc, out_dbl, midRun_vote,
    rkStep_three, delimit_eq (delimit _ ++ wt), dbl_append]
  simp [scan, outStep, ballotHead]

-- The pass over the manipulator weights: a vote of each weight with the ballot ranking `d` last.
private def extraVotes (d : ℕ) : List Bool → List Bool :=
  blocks (dbl (delimit (bitEncode (vetoBallot d)))) (fun b => [true, b]) (fun _ => [false])

private theorem extraVotes_flatten (d : ℕ) (bs : List (List Bool)) :
    extraVotes d (bs.map delimit).flatten =
      ((bs.map fun f => delimit (bitEncode (vetoBallot d)) ++ f).map delimit).flatten := by
  induction bs with
  | nil => simp [extraVotes]
  | cons f bs ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [extraVotes, blocks_frame, ← extraVotes, ih, delimit_eq (delimit _ ++ f), dbl_append]
    simp [dbl, List.append_assoc]

-- The veto instance for the preferred candidate `k`, from the vote list `field true false x` and
-- the manipulator weights `field true false (field false true x)` of the instance `x`.
private def branch (k : ℕ) (x : List Bool) : List Bool :=
  delimit (field true false x ++ field true false x ++ midVotes (field true false x) ++
    extraVotes (lowOpponent k) (field true false (field false true x)) ++
    extraVotes (highOpponent k) (field true false (field false true x))) ++
    (delimit (field true false (field false true x)) ++ encodeNat k)

-- Whether the preferred candidate is `k`, read off the third field.
private def pTest (k : ℕ) (x : List Bool) : Bool :=
  decide (leafRes ((field false true (field false true x)).foldl leafStep 0) = k)

-- The map of the reduction to veto manipulation.
private def bordaVetoMap (x : List Bool) : List Bool :=
  if instanceValid x then
    (if pTest 0 x then branch 0 x else if pTest 1 x then branch 1 x else branch 2 x)
  else bitEncode (([], [], 3) : CoalitionalManipulationInstance)

/-! #### Polynomial time -/

private theorem isPolyTime_branch (k : ℕ) : ComplexityTheory.IsPolyTime (branch k) := by
  have hA : ComplexityTheory.IsPolyTime fun x => field true false x := polyField true false
  have hB : ComplexityTheory.IsPolyTime fun x => field true false (field false true x) :=
    (polyField false true).comp (polyField true false)
  have hM : ComplexityTheory.IsPolyTime fun x => midVotes (field true false x) :=
    hA.comp (polyScan _ _ _)
  have hE (d : ℕ) :
      ComplexityTheory.IsPolyTime fun x => extraVotes d (field true false (field false true x)) :=
    hB.comp (polyBlocks _ _ _)
  have hV : ComplexityTheory.IsPolyTime fun x =>
      field true false x ++ field true false x ++ midVotes (field true false x) ++
        extraVotes (lowOpponent k) (field true false (field false true x)) ++
        extraVotes (highOpponent k) (field true false (field false true x)) :=
    polyAppend (polyAppend (polyAppend (polyAppend hA hA) hM) (hE _)) (hE _)
  exact polyAppend (hV.comp polyDelimit) (polyAppend (hB.comp polyDelimit) (polyConst _))

private theorem isPolyTime_pTest (k : ℕ) : ComplexityTheory.IsPolyTime (pTest k) :=
  ((polyField false true).comp (polyField false true)).comp
    (isPolyTime_foldl leafStep 0 fun q => decide (leafRes q = k))

private theorem isPolyTime_bordaVetoMap : ComplexityTheory.IsPolyTime bordaVetoMap :=
  polyIte isPolyTime_instanceValid
    (polyIte (isPolyTime_pTest 0) (isPolyTime_branch 0)
      (polyIte (isPolyTime_pTest 1) (isPolyTime_branch 1) (isPolyTime_branch 2)))
    (polyConst _)

/-! #### Decoding -/

-- The middle-candidate pass on the frames of a well-formed vote list.
private theorem midVotes_decode : ∀ (vs : List (List Bool)) (S : List (List ℕ × ℕ)),
    vs.mapM (bitDecode (α := List ℕ × ℕ)) = some S → (∀ v ∈ S, IsRanking v.1) →
    ∃ gs : List (List Bool), midVotes (frameList vs) = frameList gs ∧
      gs.mapM (bitDecode (α := List ℕ × ℕ)) =
        some (S.map fun v => (vetoBallot (v.1.getD 1 0), v.2))
  | [], S, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | v :: vs, S, h, hS => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨e, he, S', hS', rfl⟩ := h
    obtain ⟨gs, hg, hgs⟩ :=
      midVotes_decode vs S' hS' fun u hu => hS u (List.mem_cons_of_mem _ hu)
    obtain ⟨es, wb, rfl, rfl⟩ := vote_raw he
    have hr : IsRanking (es.map decodeNat) := hS _ List.mem_cons_self
    have hlen : es.length = 3 := by
      rw [← List.length_map (f := decodeNat)]
      exact hr.length_eq
    match es, hlen, hr with
    | [e₀, e₁, e₂], _, hr =>
      have hmid : leafRes (e₁.foldl leafStep 0) = decodeNat e₁ := by
        have := mid_lt hr
        rw [leafClass_eq]
        simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero] at this
        omega
      refine ⟨(delimit (bitEncode (vetoBallot (leafRes (e₁.foldl leafStep 0)))) ++ wb) :: gs,
        ?_, ?_⟩
      · change midVotes (delimit (delimit (([e₀, e₁, e₂].map delimit).flatten) ++ wb) ++
          frameList vs) = delimit _ ++ frameList gs
        rw [midVotes_vote, hg]
      · rw [List.mapM_cons, decode_prod_delimit, bitDecode_bitEncode, hgs, hmid]
        rfl

private theorem extra_decode (d : ℕ) (bs : List (List Bool)) :
    (bs.map fun f => delimit (bitEncode (vetoBallot d)) ++ f).mapM
        (bitDecode (α := List ℕ × ℕ)) =
      some ((bs.map decodeNat).map fun w => (vetoBallot d, w)) := by
  induction bs with
  | nil => rfl
  | cons f bs ih =>
    rw [List.map_cons, List.mapM_cons, decode_prod_delimit, bitDecode_bitEncode, ih]
    rfl

-- On a well-formed instance, the branch of its preferred candidate writes the veto instance.
private theorem branch_decode {x : List Bool} {S : List (List ℕ × ℕ)} {ws : List ℕ} {p : ℕ}
    (hx : bitDecode (α := CoalitionalManipulationInstance) x = some (S, ws, p))
    (hS : ∀ v ∈ S, IsRanking v.1) :
    bitDecode (α := CoalitionalManipulationInstance) (branch p x) =
      some (vetoVotes S ws p, ws, p) := by
  obtain ⟨vs, bs, c, rfl, hvs, rfl, -⟩ := raw_of_bitDecode hx
  obtain ⟨gs, hg, hgs⟩ := midVotes_decode vs S hvs hS
  have hA : field true false (delimit (frameList vs) ++ (delimit (frameList bs) ++ c)) =
      frameList vs := by
    simp [field_delimit]
  have hB : field true false (field false true
      (delimit (frameList vs) ++ (delimit (frameList bs) ++ c))) = frameList bs := by
    simp [field_delimit]
  have hV : frameList vs ++ frameList vs ++ frameList gs ++
      extraVotes (lowOpponent p) (frameList bs) ++ extraVotes (highOpponent p) (frameList bs) =
      frameList (vs ++ vs ++ gs ++
        bs.map (fun f => delimit (bitEncode (vetoBallot (lowOpponent p))) ++ f) ++
        bs.map (fun f => delimit (bitEncode (vetoBallot (highOpponent p))) ++ f)) := by
    simp only [frameList, extraVotes_flatten, List.map_append, List.flatten_append]
  have hn : bitDecode (α := ℕ) (encodeNat p) = some p := congrArg some (decode_encodeNat p)
  unfold branch
  rw [hA, hB, hg, hV, decode_prod_delimit, decode_prod_delimit, decode_frameList,
    decode_frameList, mapM_decode_nat, hn]
  simp only [List.mapM_append, hvs, hgs, extra_decode, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.map_some]
  rfl

private theorem bordaVetoMap_valid {x : List Bool} {S : List (List ℕ × ℕ)} {ws : List ℕ} {p : ℕ}
    (hx : bitDecode (α := CoalitionalManipulationInstance) x = some (S, ws, p))
    (hS : ∀ v ∈ S, IsRanking v.1) (hp : p < 3) : bordaVetoMap x = branch p x := by
  have hv : instanceValid x = true := (instanceValid_eq_true_iff x).mpr ⟨S, ws, p, hx, hS, hp⟩
  obtain ⟨vs, bs, c, rfl, -, -, hc⟩ := raw_of_bitDecode hx
  have ht (k : ℕ) :
      pTest k (delimit (frameList vs) ++ (delimit (frameList bs) ++ c)) = decide (p = k) := by
    simp only [pTest, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [leafClass_eq, ← hc, Nat.min_eq_left (by omega)]
  unfold bordaVetoMap
  rw [ite_eq_left hv, ht, ht]
  interval_cases p <;> simp

private theorem bordaVetoMap_invalid {x : List Bool} (hv : ¬ instanceValid x = true) :
    bordaVetoMap x = bitEncode (([], [], 3) : CoalitionalManipulationInstance) := by
  unfold bordaVetoMap
  rw [ite_eq_right hv]

end MembershipMap

open Cslib.Complexity.Karp.ManipulationInstance in
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationVeto in
/-- **CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for Borda with three candidates belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem coalitionalManipulationBorda_mem_NP :
    coalitionalManipulationBordaDec ∈ Cslib.Complexity.NP := by
  classical
  refine ComplexityTheory.mem_NP_of_polyManyOneRed coalitionalManipulationVeto_mem_NP
    ⟨bordaVetoMap, isPolyTime_bordaVetoMap, fun x => ?_⟩
  by_cases hv : instanceValid x = true
  · obtain ⟨S, ws, p, hx, hS, hp⟩ := (instanceValid_eq_true_iff x).mp hv
    have hw : WellFormed (S, ws, p) := ⟨hS, hp⟩
    rw [bordaVetoMap_valid hx hS hp]
    delta coalitionalManipulationBordaDec coalitionalManipulationVetoDec
    simp only [hx, branch_decode hx hS]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right hw,
      and_iff_right (vetoVotes_wellFormed S ws p hw)]
    exact bordaFeasible_iff_vetoFeasible S ws p hw
  · rw [bordaVetoMap_invalid hv]
    have hk : coalitionalManipulationVetoDec
        (bitEncode (([], [], 3) : CoalitionalManipulationInstance)) = false := by
      delta coalitionalManipulationVetoDec
      simp only [bitDecode_bitEncode]
      exact decide_eq_false fun h => absurd h.1.2 (by decide)
    rw [hk]
    delta coalitionalManipulationBordaDec
    split
    · rename_i i hi
      obtain ⟨S, ws, p⟩ := i
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨hS, hp⟩, -⟩
      exact hv ((instanceValid_eq_true_iff x).mpr ⟨S, ws, p, hi, hS, hp⟩)
    · rfl

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
