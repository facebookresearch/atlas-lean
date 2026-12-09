/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingDefs

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceMultiprocessorSchedulingInstance) :
    precedenceMultiprocessorSchedulingDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceMultiprocessorSchedulingFeasible i := by
  simp [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode]

/-- Two unit jobs, job `0` before job `1`, one machine, deadline `D`. -/
private abbrev chain (D : ℕ) : PrecedenceMultiprocessorSchedulingInstance :=
  ([1, 1], [(0, 1)], 1, D)

/-- The pair `(0, 1)` names two different jobs, and the order `0, 1` respects it; the deadline
plays no part. -/
private theorem chain_wellFormed (D : ℕ) : WellFormed (chain D) := by
  have h : WellFormed (chain 0) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, by decide, [0, 1], by decide, by decide⟩
  exact h

/-- Job `1` runs after job `0` on the one machine and finishes at `2`. -/
private theorem chain_two : PrecedenceMultiprocessorSchedulingFeasible (chain 2) :=
  ⟨[0, 1], rfl, [0, 0], rfl, by decide, by decide, by decide, by decide⟩

/-- Job `1` cannot start before `1`, so it misses the deadline `1`. -/
private theorem chain_one : ¬ PrecedenceMultiprocessorSchedulingFeasible (chain 1) := by
  rintro ⟨s, -, μ, -, -, hD, hP, -⟩
  have h1 := hD 1 (by decide)
  have h01 := hP (0, 1) (by simp)
  change s.getD 1 0 + 1 ≤ 1 at h1
  change s.getD 0 0 + 1 ≤ s.getD 1 0 at h01
  omega

/-- Without the precedence pair, two machines run both jobs at `0`. -/
example : PrecedenceMultiprocessorSchedulingFeasible ([1, 1], [], 2, 1) :=
  ⟨[0, 0], rfl, [0, 1], rfl, by decide, by decide, by decide, by decide⟩

/-- The decision problem accepts the encoding of `chain 2`. -/
example : precedenceMultiprocessorSchedulingDec (bitEncode (chain 2)) = true := by
  simp [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode, chain_wellFormed, chain_two]

/-- It rejects the encoding of the well-formed instance `chain 1`. -/
example : WellFormed (chain 1) ∧
    precedenceMultiprocessorSchedulingDec (bitEncode (chain 1)) = false :=
  ⟨chain_wellFormed 1, by
    simp [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode, chain_one]⟩

/-- Malformed: the pair `(5, 0)` names a missing job, whose start and duration read as `0`, so the
instance is feasible. -/
example : PrecedenceMultiprocessorSchedulingFeasible ([1], [(5, 0)], 1, 1) ∧
    ¬ WellFormed (([1], [(5, 0)], 1, 1) : PrecedenceMultiprocessorSchedulingInstance) :=
  ⟨⟨[0], rfl, [0], rfl, by decide, by decide, by decide, by decide⟩,
    fun h => absurd (h (5, 0) (by simp)).1 (by decide)⟩

/-- Malformed: a pair from a job to itself. -/
example : ¬ WellFormed (([1], [(0, 0)], 1, 1) : PrecedenceMultiprocessorSchedulingInstance) :=
  fun h => absurd (h (0, 0) (by simp)).2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceMultiprocessorSchedulingDec [true] = false := by
  have h : bitDecode (α := PrecedenceMultiprocessorSchedulingInstance) [true] = none := rfl
  simp [precedenceMultiprocessorSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
