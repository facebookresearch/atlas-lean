/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8878Zstd.Spec.Fse

/-!
# Properties of the FSE table-description specification

`decodeNCountRaw_total`: every decoded description distributes exactly `2^Accuracy_Log`
probability points (§4.1.1: decoding completes when the cumulated total reaches
`1 << Accuracy_Log`, and a total above it is corrupt). `decodeNCount_total`: an accepted
description also has two or more nonzero probabilities and the expected symbol count.
-/

namespace Rfc8878Zstd.Spec

theorem totalPoints_append (a b : List Int) :
    totalPoints (a ++ b) = totalPoints a + totalPoints b := by
  unfold totalPoints
  rw [List.map_append, List.foldr_append]
  generalize (b.map points).foldr (· + ·) 0 = t
  induction a with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; omega

theorem totalPoints_replicate_zero (n : Nat) : totalPoints (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    unfold totalPoints at *
    simp only [List.map_cons, List.foldr_cons, ih]
    rfl

theorem totalPoints_single (p : Int) : totalPoints [p] = points p := by
  unfold totalPoints; simp

/-- Zero-repeat flags add no probability points. -/
theorem zeroRepeats_total (b : Bytes) (maxSymbol : Nat) (pos symbol : Nat) (acc : List Int) :
    ∀ r, zeroRepeats b maxSymbol pos symbol acc = some r →
      totalPoints r.1.2.2 = totalPoints acc := by
  fun_induction zeroRepeats b maxSymbol pos symbol acc <;> intro r h
  · cases h
  · cases h
  · cases h
  · rename_i pos symbol acc h1 rr h2 acc2 h3 res hres hrec ih
    cases h
    rw [ih _ hrec]
    show totalPoints (acc ++ List.replicate rr 0) = _
    rw [totalPoints_append, totalPoints_replicate_zero, Nat.add_zero]
  · rename_i pos symbol acc h1 rr h2 acc2 h3
    cases h
    show totalPoints (acc ++ List.replicate rr 0) = _
    rw [totalPoints_append, totalPoints_replicate_zero, Nat.add_zero]

/-- The probability loop keeps `points so far + remaining` constant and stops at 0. -/
theorem probLoop_total (b : Bytes) (maxSymbol : Nat) (pos remaining symbol : Nat)
    (acc : List Int) :
    ∀ pos' probs, probLoop b maxSymbol pos remaining symbol acc = some (pos', probs) →
      totalPoints probs = totalPoints acc + remaining := by
  fun_induction probLoop b maxSymbol pos remaining symbol acc <;> intro pos' probs h
  · cases h; rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i pos0 rem0 sym0 acc0 hr0 hms v used hdv hb p hp acc1 pos1 rem1 hp0 pos2 sym2 acc2
      hsy hz ih
    rw [ih _ _ h]
    have hz' := zeroRepeats_total b maxSymbol pos1 (sym0 + 1) acc1 _ hz
    rw [hz']
    show totalPoints (acc0 ++ [p]) + (rem0 - points p) = _
    rw [totalPoints_append, totalPoints_single]
    have : points p ≤ rem0 := Nat.le_of_not_lt hp
    omega
  · rename_i pos0 rem0 sym0 acc0 hr0 hms v used hdv hb p hp acc1 pos1 rem1 hp0 ih
    rw [ih _ _ h]
    show totalPoints (acc0 ++ [p]) + (rem0 - points p) = _
    rw [totalPoints_append, totalPoints_single]
    have : points p ≤ rem0 := Nat.le_of_not_lt hp
    omega

/-- **Every decoded FSE description sums to `2^Accuracy_Log`.** -/
theorem decodeNCountRaw_total (b : Bytes) (maxSymbol maxLog : Nat) (n : NCount)
    (h : decodeNCountRaw b maxSymbol maxLog = some n) :
    totalPoints n.probs = 2 ^ n.accuracyLog ∧ n.accuracyLog ≤ maxLog ∧ 5 ≤ n.accuracyLog := by
  unfold decodeNCountRaw at h
  by_cases h1 : 8 * b.length < 4
  · rw [iteT h1] at h; cases h
  rw [iteF h1] at h
  dsimp only at h
  by_cases h2 : maxLog < bits b 0 4 + 5
  · rw [iteT h2] at h; cases h
  rw [iteF h2] at h
  cases hp : probLoop b maxSymbol 4 (2 ^ (bits b 0 4 + 5)) 0 [] with
  | none => rw [hp] at h; cases h
  | some r =>
    obtain ⟨pos, probs⟩ := r
    rw [hp] at h
    cases h
    refine ⟨?_, Nat.le_of_not_lt h2, Nat.le_add_left _ _⟩
    rw [probLoop_total b maxSymbol 4 _ 0 [] pos probs hp]
    exact Nat.zero_add _

theorem decodeNCountWithin_raw {b : Bytes} {maxSymbol maxLog : Nat} {n : NCount}
    (h : decodeNCountWithin b maxSymbol maxLog = some n) :
    decodeNCountRaw b maxSymbol maxLog = some n ∧ 2 ≤ nonzeroCount n.probs ∧
      n.probs.length ≤ 256 := by
  unfold decodeNCountWithin at h
  cases hr : decodeNCountRaw b maxSymbol maxLog with
  | none => rw [hr] at h; cases h
  | some m =>
    rw [hr] at h
    dsimp only at h
    by_cases h2 : 2 ≤ nonzeroCount m.probs ∧ m.probs.length ≤ 256
    · rw [iteT h2] at h; cases h; exact ⟨rfl, h2⟩
    · rw [iteF h2] at h; cases h

theorem decodeNCount_within {b : Bytes} {expected maxLog : Nat} {n : NCount}
    (h : decodeNCount b expected maxLog = some n) :
    decodeNCountWithin b (expected - 1) maxLog = some n ∧ n.probs.length = expected ∧
      expected ≤ 256 := by
  unfold decodeNCount at h
  by_cases h256 : 256 < expected
  · rw [iteT h256] at h; cases h
  rw [iteF h256] at h
  have h256' : expected ≤ 256 := Nat.le_of_not_lt h256
  cases hr : decodeNCountWithin b (expected - 1) maxLog with
  | none => rw [hr] at h; cases h
  | some m =>
    rw [hr] at h
    dsimp only at h
    by_cases h2 : m.probs.length = expected
    · rw [iteT h2] at h; cases h; exact ⟨rfl, h2, h256'⟩
    · rw [iteF h2] at h; cases h

/-- **Every accepted FSE description** sums to `2^Accuracy_Log` and has at least two symbols with
a nonzero probability; under the exact reading it has the expected number of symbols. -/
theorem decodeNCount_total (b : Bytes) (expected maxLog : Nat) (n : NCount)
    (h : decodeNCount b expected maxLog = some n) :
    totalPoints n.probs = 2 ^ n.accuracyLog ∧ n.accuracyLog ≤ maxLog ∧
      2 ≤ nonzeroCount n.probs ∧ n.probs.length = expected ∧ expected ≤ 256 := by
  obtain ⟨hw, hl, he⟩ := decodeNCount_within h
  obtain ⟨hr, h2, _⟩ := decodeNCountWithin_raw hw
  obtain ⟨ht, hm, _⟩ := decodeNCountRaw_total b _ maxLog n hr
  exact ⟨ht, hm, h2, hl, he⟩

end Rfc8878Zstd.Spec
