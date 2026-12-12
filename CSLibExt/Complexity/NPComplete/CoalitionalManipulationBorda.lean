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
import Mathlib.Tactic.IntervalCases

/-!
# PARTITION reduces to Borda coalitional weighted manipulation

This module proves `partitionDec_polyManyOneRed_coalitionalManipulationBorda`: PARTITION reduces
in polynomial time to CONSTRUCTIVE COALITIONAL WEIGHTED MANIPULATION for the Borda rule with three
candidates, the scoring rule with vector `(2, 1, 0)`.

The reduction sends numbers `a₁, …, aₙ` with sum `s` to the instance with preferred candidate
`0`, manipulator weights `4a₁, …, 4aₙ`, and three nonmanipulator votes: `([1, 2, 0], 2s)`,
`([2, 1, 0], 2s)` and `([0, 2, 1], 1)`. Before manipulation, candidate `0` has `2` points,
candidate `1` has `6s` and candidate `2` has `6s + 1`. If the manipulators rank `0` first, `0`
gains `8s`, and `1` and `2` gain four times the total of the numbers whose manipulators rank them
second. So `0` wins exactly when each of these two totals is at most `s / 2`, that is, when the
numbers split into two halves of equal sum. A manipulator that does not rank `0` first only lowers
the margin of `0`; the proof counts points rather than moving `0` to the top.

The bit-level map composes the polynomial-time PARTITION-to-SUBSET-SUM machine
`reduceToSubsetSum`, which doubles the numbers and writes their sum first, the doubling pass
`DoubleStream.transform`, which doubles every number again, and a finite-state reframing pass
that writes the Borda instance, with the doubled sum as the weight of the first two votes.

Source: V. Conitzer, T. Sandholm and J. Lang, "When are elections with few candidates hard to
manipulate?", Journal of the ACM 54(3) (2007), Article 14, Theorem 6 and Corollary 1, read in the
authors' posting https://www.lamsade.dauphine.fr/~lang/papers/csl08.pdf (the version read, p. 15).
They reduce PARTITION with numbers `k₁, …, kₙ` of sum `2K` to the instance with manipulator weights
`(α₁ + α₂) kᵢ` and two nonmanipulator votes of weight `(2α₁ - α₂) K - 1` ranking `(a, b, p)` and
`(b, a, p)`, for a scoring vector `(α₁, α₂, 0)` with `α₂ ≥ 2`. The instance here, with the vector
`(2, 1, 0)` itself, is derived here: its weights are produced by the existing doubling passes,
without a subtraction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.Partition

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

-- Each bit `c` written as `true, c`: a delimited block without its final `false`.
private def dbl (l : List Bool) : List Bool := l.flatMap fun c => [true, c]

private theorem delimit_eq (l : List Bool) : delimit l = dbl l ++ [false] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [delimit, dbl, ih]

private theorem dbl_append (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := by
  simp [dbl]

private theorem dbl_dbl (l : List Bool) :
    dbl (dbl l) = l.flatMap fun c => [true, true, true, c] := by
  induction l with
  | nil => rfl
  | cons c l ih => simpa [dbl] using ih

-- The fixed bits before the first copy of the weight: the first vote's ranking, inside the frames
-- of the vote list and of the vote.
private def bordaHead : List Bool :=
  (delimit (bitEncode ([1, 2, 0] : List ℕ))).flatMap fun c => [true, true, true, c]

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
  bordaHead ++ (quad (field true false y) ++ (bordaMid ++ (quad (field true false y) ++
    (bordaTail ++ delimit (field false true y)))))

-- The map of the reduction: PARTITION to SUBSET-SUM, doubling, and reframing.
private def bordaMap : List Bool → List Bool :=
  bordaFrame ∘ DoubleStream.transform .start ∘ reduceToSubsetSum

-- A constant output is a finite-state scan.
private theorem polyConst (c : List Bool) : ComplexityTheory.IsPolyTime fun _ : List Bool => c := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), ([] : List Bool))) (fun _ => c) () =
      fun _ => c := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  exact h ▸ polyScan _ _ _

private theorem isPolyTime_bordaFrame : ComplexityTheory.IsPolyTime bordaFrame :=
  polyAppend (polyConst bordaHead)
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

private theorem bitEncode_triple (S : List (List ℕ × ℕ)) (T : List ℕ) (p : ℕ) :
    bitEncode ((S, T, p) : List (List ℕ × ℕ) × List ℕ × ℕ) =
      delimit (bitEncode S) ++ (delimit (bitEncode T) ++ encodeNat p) := rfl

private theorem bitEncode_listNat (T : List ℕ) :
    bitEncode T = T.flatMap fun a => delimit (encodeNat a) := by
  change ((T.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, Function.comp_def]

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
  simp only [ite_true, quad_eq, bordaHead, bordaMid, bordaTail, ← dbl_dbl]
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

end MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda
